// png-squeeze: a lossless PNG recompressor for screenshots.
//
// Reads each /input/<id>/image.png (a stored, unfiltered RGBA PNG) and writes the same image to
// /output/<id>/image.png in as few bytes as possible, losslessly: every pixel's red, green, blue and
// alpha decode exactly as in the input, including the colour of fully transparent pixels.
//
// Method, per image (all choices are pure functions of the input bytes, so two runs agree exactly):
//   1. Decode the input PNG to RGBA.
//   2. Build every lossless representation that applies: palette (colour type 3, when the image holds
//      at most 256 distinct RGBA colours), grey (type 0) or grey+alpha (type 4) when every pixel has
//      R = G = B, RGB (type 2) when alpha is everywhere opaque, RGB/grey with a tRNS colour when alpha
//      is binary with a single transparent colour, and always RGBA (type 6).
//   3. For each representation, filter the rows two ways (a fixed Paeth pass, and a per-row adaptive
//      pass that picks the filter whose row has the least sum of absolute signed residuals) and
//      deflate each at zlib level 9; keep the smallest file. The winning representation also gets one
//      extra deflate attempt with the Z_FILTERED strategy.
// Only Node's built-in modules are used; nothing is installed, nothing is read from the network, the
// clock or the environment beyond the input/output directory variables the harness itself sets.
import { existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants as ZC, deflateSync, inflateSync } from 'node:zlib';

// --------------------------------------------------------------------------- CRC32 / chunk writing
const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_TABLE[n] = c;
}
function crc32(buf) {
  let c = -1;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function chunk(type, data) {
  const out = new Uint8Array(data.length + 12);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out.subarray(4, 8 + data.length)));
  return out;
}
const PNG_SIG = new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]);
function pngFile(width, height, colorType, plte, trns, idat) {
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, width);
  dv.setUint32(4, height);
  ihdr[8] = 8; // bit depth 8, always: the checker accepts nothing else
  ihdr[9] = colorType;
  const parts = [PNG_SIG, chunk('IHDR', ihdr)];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let at = 0;
  for (const p of parts) {
    out.set(p, at);
    at += p.length;
  }
  return out;
}

// --------------------------------------------------------------------------- PNG decoding (input)
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}
function unfilter(raw, rowBytes, height, bpp) {
  const out = new Uint8Array(rowBytes * height);
  for (let y = 0; y < height; y++) {
    const f = raw[y * (rowBytes + 1)];
    const ro = y * (rowBytes + 1) + 1;
    const oo = y * rowBytes;
    const po = oo - rowBytes;
    for (let x = 0; x < rowBytes; x++) {
      const v = raw[ro + x];
      const left = x >= bpp ? out[oo + x - bpp] : 0;
      const up = y > 0 ? out[po + x] : 0;
      const upLeft = y > 0 && x >= bpp ? out[po + x - bpp] : 0;
      let r;
      if (f === 0) r = v;
      else if (f === 1) r = v + left;
      else if (f === 2) r = v + up;
      else if (f === 3) r = v + ((left + up) >> 1);
      else r = v + paeth(left, up, upLeft);
      out[oo + x] = r & 0xff;
    }
  }
  return out;
}
// Decodes a PNG of colour type 6 (RGBA), 2 (RGB), 4 (grey+alpha) or 0 (grey), bit depth 8,
// non-interlaced, to an RGBA buffer. Throws on anything else; the caller falls back to a copy.
function decodeToRgba(bytes) {
  if (bytes.length < 8) throw new Error('short file');
  let width = 0;
  let height = 0;
  let colorType = -1;
  let bitDepth = 0;
  const idats = [];
  let pos = 8;
  while (pos + 8 <= bytes.length) {
    const len = ((bytes[pos] << 24) | (bytes[pos + 1] << 16) | (bytes[pos + 2] << 8) | bytes[pos + 3]) >>> 0;
    const type = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = ((data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3]) >>> 0;
      height = ((data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7]) >>> 0;
      bitDepth = data[8];
      colorType = data[9];
      if (data[12] !== 0) throw new Error('interlaced input not handled');
    } else if (type === 'IDAT') {
      idats.push(data);
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  if (bitDepth !== 8) throw new Error('bit depth not 8');
  const channels = colorType === 6 ? 4 : colorType === 2 ? 3 : colorType === 4 ? 2 : colorType === 0 ? 1 : 0;
  if (channels === 0) throw new Error('unsupported colour type ' + colorType);
  let total = 0;
  for (const d of idats) total += d.length;
  const zdata = new Uint8Array(total);
  let at = 0;
  for (const d of idats) {
    zdata.set(d, at);
    at += d.length;
  }
  const raw = inflateSync(zdata);
  const px = unfilter(raw, width * channels, height, channels);
  const npix = width * height;
  const rgba = new Uint8Array(npix * 4);
  if (colorType === 6) {
    rgba.set(px);
  } else if (colorType === 2) {
    for (let i = 0, j = 0; i < npix; i++, j += 3) {
      rgba[i * 4] = px[j];
      rgba[i * 4 + 1] = px[j + 1];
      rgba[i * 4 + 2] = px[j + 2];
      rgba[i * 4 + 3] = 255;
    }
  } else if (colorType === 4) {
    for (let i = 0, j = 0; i < npix; i++, j += 2) {
      rgba[i * 4] = px[j];
      rgba[i * 4 + 1] = px[j];
      rgba[i * 4 + 2] = px[j];
      rgba[i * 4 + 3] = px[j + 1];
    }
  } else {
    for (let i = 0; i < npix; i++) {
      rgba[i * 4] = px[i];
      rgba[i * 4 + 1] = px[i];
      rgba[i * 4 + 2] = px[i];
      rgba[i * 4 + 3] = 255;
    }
  }
  return { width, height, rgba };
}

// --------------------------------------------------------------------------- filtering (output)
function filterRowInto(type, row, prev, bpp, out) {
  const n = row.length;
  if (type === 0) {
    out.set(row);
    return;
  }
  for (let x = 0; x < n; x++) {
    const left = x >= bpp ? row[x - bpp] : 0;
    const up = prev ? prev[x] : 0;
    const upLeft = prev && x >= bpp ? prev[x - bpp] : 0;
    let pred = 0;
    if (type === 1) pred = left;
    else if (type === 2) pred = up;
    else if (type === 3) pred = (left + up) >> 1;
    else pred = paeth(left, up, upLeft);
    out[x] = (row[x] - pred) & 0xff;
  }
}
function filterFixed(data, rowBytes, height, bpp, type) {
  const out = new Uint8Array((rowBytes + 1) * height);
  const scratch = new Uint8Array(rowBytes);
  for (let y = 0; y < height; y++) {
    const row = data.subarray(y * rowBytes, (y + 1) * rowBytes);
    const prev = y > 0 ? data.subarray((y - 1) * rowBytes, y * rowBytes) : null;
    filterRowInto(type, row, prev, bpp, scratch);
    const oo = y * (rowBytes + 1);
    out[oo] = type;
    out.set(scratch, oo + 1);
  }
  return out;
}
// Per-row adaptive filtering: for each row, try all five filters and keep the one whose filtered
// bytes have the smallest sum of absolute values read as signed bytes (the classic MSAD heuristic).
// Filters are tried Paeth first and a tie keeps the earlier filter, so the choice is deterministic.
function filterAdaptive(data, rowBytes, height, bpp) {
  const out = new Uint8Array((rowBytes + 1) * height);
  const scratch = new Uint8Array(rowBytes);
  const ORDER = [4, 3, 1, 2, 0];
  for (let y = 0; y < height; y++) {
    const row = data.subarray(y * rowBytes, (y + 1) * rowBytes);
    const prev = y > 0 ? data.subarray((y - 1) * rowBytes, y * rowBytes) : null;
    let bestType = 0;
    let bestScore = Infinity;
    let bestRow = null;
    for (const t of ORDER) {
      filterRowInto(t, row, prev, bpp, scratch);
      let score = 0;
      for (let x = 0; x < rowBytes; x++) {
        const v = scratch[x];
        score += v < 128 ? v : 256 - v;
      }
      if (score < bestScore) {
        bestScore = score;
        bestType = t;
        bestRow = new Uint8Array(scratch);
      }
    }
    const oo = y * (rowBytes + 1);
    out[oo] = bestType;
    out.set(bestRow, oo + 1);
  }
  return out;
}

// A second adaptive pass whose row score is the filtered row's byte entropy (estimated bits), which
// tracks the deflater's cost more closely than MSAD on smooth, photo-like rows. For a row of fixed
// length, minimising entropy is maximising sum(c * log2(c)) over the byte histogram; the table holds
// that term for every count a row byte can reach.
const CLOG_TABLE = new Float64Array(8192);
for (let c = 2; c < CLOG_TABLE.length; c++) CLOG_TABLE[c] = c * Math.log2(c);
function filterAdaptiveEntropy(data, rowBytes, height, bpp) {
  const out = new Uint8Array((rowBytes + 1) * height);
  const scratch = new Uint8Array(rowBytes);
  const hist = new Int32Array(256);
  const ORDER = [4, 3, 1, 2, 0];
  for (let y = 0; y < height; y++) {
    const row = data.subarray(y * rowBytes, (y + 1) * rowBytes);
    const prev = y > 0 ? data.subarray((y - 1) * rowBytes, y * rowBytes) : null;
    let bestType = 0;
    let bestScore = -Infinity;
    let bestRow = null;
    for (const t of ORDER) {
      filterRowInto(t, row, prev, bpp, scratch);
      hist.fill(0);
      for (let x = 0; x < rowBytes; x++) hist[scratch[x]]++;
      let score = 0;
      for (let b = 0; b < 256; b++) score += CLOG_TABLE[hist[b]];
      if (score > bestScore) {
        bestScore = score;
        bestType = t;
        bestRow = new Uint8Array(scratch);
      }
    }
    const oo = y * (rowBytes + 1);
    out[oo] = bestType;
    out.set(bestRow, oo + 1);
  }
  return out;
}

// --------------------------------------------------------------------------- the squeeze itself
function squeeze(srcBytes) {
  const { width, height, rgba } = decodeToRgba(srcBytes);
  const npix = width * height;

  // One pass over the pixels: colour census (for a palette), greyness, and the alpha facts that
  // decide which lossless representations exist.
  const colorIndex = new Map();
  const paletteIdx = new Uint8Array(npix);
  let paletteOk = true;
  const grey = new Uint8Array(npix);
  let allGrey = true;
  let alphaOpaque = true;
  let alphaBinary = true;
  let transRgb = -1; // the single RGB shared by every fully transparent pixel, or -1
  let transRgbMixed = false;
  for (let i = 0; i < npix; i++) {
    const r = rgba[i * 4];
    const g = rgba[i * 4 + 1];
    const b = rgba[i * 4 + 2];
    const a = rgba[i * 4 + 3];
    if (r !== g || g !== b) allGrey = false;
    else grey[i] = r;
    if (a !== 255) {
      alphaOpaque = false;
      if (a !== 0) alphaBinary = false;
      else {
        const key = (r << 16) | (g << 8) | b;
        if (transRgb === -1) transRgb = key;
        else if (transRgb !== key) transRgbMixed = true;
      }
    }
    if (paletteOk) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      let idx = colorIndex.get(key);
      if (idx === undefined) {
        if (colorIndex.size >= 256) {
          paletteOk = false;
        } else {
          idx = colorIndex.size;
          colorIndex.set(key, idx);
        }
      }
      if (paletteOk) paletteIdx[i] = idx;
    }
  }

  // Candidate representations: { colorType, bpp, data, plte, trns }.
  const candidates = [];
  if (paletteOk) {
    const n = colorIndex.size;
    const plte = new Uint8Array(n * 3);
    const alphas = new Uint8Array(n).fill(255);
    for (const [key, idx] of colorIndex) {
      plte[idx * 3] = (key >>> 24) & 0xff;
      plte[idx * 3 + 1] = (key >>> 16) & 0xff;
      plte[idx * 3 + 2] = (key >>> 8) & 0xff;
      alphas[idx] = key & 0xff;
    }
    let lastAlpha = -1;
    for (let i = 0; i < n; i++) if (alphas[i] !== 255) lastAlpha = i;
    candidates.push({
      colorType: 3,
      bpp: 1,
      data: paletteIdx,
      plte,
      trns: lastAlpha >= 0 ? alphas.subarray(0, lastAlpha + 1) : null,
    });
  }
  if (allGrey) {
    if (alphaOpaque) {
      candidates.push({ colorType: 0, bpp: 1, data: grey, plte: null, trns: null });
    } else if (alphaBinary && !transRgbMixed && transRgb >= 0) {
      const gv = (transRgb >>> 16) & 0xff;
      candidates.push({
        colorType: 0,
        bpp: 1,
        data: grey,
        plte: null,
        trns: new Uint8Array([0, gv]),
      });
    }
    if (!alphaOpaque) {
      const la = new Uint8Array(npix * 2);
      for (let i = 0; i < npix; i++) {
        la[i * 2] = grey[i];
        la[i * 2 + 1] = rgba[i * 4 + 3];
      }
      candidates.push({ colorType: 4, bpp: 2, data: la, plte: null, trns: null });
    }
  }
  if (alphaOpaque || (alphaBinary && !transRgbMixed && transRgb >= 0)) {
    const rgb = new Uint8Array(npix * 3);
    for (let i = 0, j = 0; i < npix; i++, j += 3) {
      rgb[j] = rgba[i * 4];
      rgb[j + 1] = rgba[i * 4 + 1];
      rgb[j + 2] = rgba[i * 4 + 2];
    }
    let trns = null;
    if (!alphaOpaque) {
      trns = new Uint8Array(6);
      const dv = new DataView(trns.buffer);
      dv.setUint16(0, (transRgb >>> 16) & 0xff);
      dv.setUint16(2, (transRgb >>> 8) & 0xff);
      dv.setUint16(4, transRgb & 0xff);
    }
    candidates.push({ colorType: 2, bpp: 3, data: rgb, plte: null, trns });
  }
  candidates.push({ colorType: 6, bpp: 4, data: rgba, plte: null, trns: null });

  // Filter and deflate each candidate; keep the smallest finished file.
  let best = null;
  for (const cand of candidates) {
    const rowBytes = width * cand.bpp;
    const variants = [
      filterAdaptive(cand.data, rowBytes, height, cand.bpp),
      filterAdaptiveEntropy(cand.data, rowBytes, height, cand.bpp),
      filterFixed(cand.data, rowBytes, height, cand.bpp, 4),
    ];
    for (const filtered of variants) {
      const idat = deflateSync(filtered, { level: 9 });
      const file = pngFile(width, height, cand.colorType, cand.plte, cand.trns, new Uint8Array(idat));
      if (!best || file.length < best.file.length) best = { cand, file, variants };
    }
  }
  // One extra deflate strategy, tried on every filtered variant of the winning representation.
  {
    const cand = best.cand;
    for (const filtered of best.variants) {
      const idat = deflateSync(filtered, { level: 9, strategy: ZC.Z_FILTERED });
      const file = pngFile(width, height, cand.colorType, cand.plte, cand.trns, new Uint8Array(idat));
      if (file.length < best.file.length) best = { cand, file, variants: best.variants };
    }
  }
  return best.file;
}

// --------------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const inPath = join(I, id, 'image.png');
  if (!existsSync(inPath)) continue;
  const src = readFileSync(inPath);
  mkdirSync(join(O, id), { recursive: true });
  let out = src;
  try {
    const squeezed = squeeze(new Uint8Array(src));
    if (squeezed.length < src.length) out = squeezed;
  } catch {
    out = src; // any failure still answers the instance, exactly, with the stored PNG itself
  }
  writeFileSync(join(O, id, 'image.png'), out);
}
