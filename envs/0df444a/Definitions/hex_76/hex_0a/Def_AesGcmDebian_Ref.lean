-- Prove2me | Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
-- name    : AesGcmDebian_Ref
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T15:31:40.523269+00:00
-- url     : https://prove2.me/theorems/760a6610-b3dd-58e3-aaa4-7479771e57cc
-- title:
--   AES (FIPS 197) and GCM (NIST SP 800-38D) on byte strings
-- statement:
--   The reference functions the contracts are stated against, written from the text of the two standards and independently of the `Arm64` semantics: AES as FIPS 197 (2023 update) specifies it, and GCM's authenticated encryption and decryption as NIST SP 800-38D specifies them, with AES as the block cipher. Every string is a list of bytes (`List (BitVec 8)`), since OpenSSL's interface takes byte strings; a length "in bits" in the standards is 8 times a length here.
--
--   **AES (namespace `Fips197`).** A state or block is a list of 16 bytes in input order: FIPS 197 §3.4 indexes the state as $s[r, c] = in[r + 4c]$, so byte $r + 4c$ of the list is row $r$, column $c$. `sboxTable` is Table 4 (row $x$, column $y$ at entry $16x + y$) and `sbox` reads it; `xtimes` is `XTIMES()` (§4.2); `subBytes`, `shiftRows` and `mixColumns` are `SUBBYTES()`, `SHIFTROWS()` and `MIXCOLUMNS()` (§5.1.1–5.1.3); `xorBytes` is bytewise exclusive or, which is `ADDROUNDKEY()` (§5.1.4) when one side is a round key. `rotWord`, `subWord` and `rcon j` (the word $[x^{j-1}, 00, 00, 00]$ of Table 5) are the helpers of §5.2. `keyExpansion key` is `KEYEXPANSION()` (§5.2, Algorithm 2) for a key of $4\,Nk$ bytes with $Nr = Nk + 6$: the words $w[0], \dots, w[4\,Nr + 3]$, each a list of 4 bytes; `expandedKey key` is their concatenation, so round key $j$ is bytes $16j$ to $16j + 15$. `rounds len` $= len/4 + 6$ is $Nr$ (10, 12, 14 for keys of 16, 24, 32 bytes, Table 3). `KeyLenOk len` says `len` is 16, 24 or 32. `cipher inp nr ek` is `CIPHER()` (§5.1, Algorithm 1) with the round keys given as the bytes `ek`, and `encrypt key inp` is `cipher inp (rounds |key|) (expandedKey key)`. The functions are total: on a key of another length they return some list, which no statement uses.
--
--   **GCM (namespace `Sp80038D`).** A 128-bit block $X = x_0 x_1 \dots x_{127}$ is the `BitVec 128` whose most significant bit is $x_0$, and 16 bytes map to a block with the first byte holding $x_0 \dots x_7$ (`blockOfBytes`, `bytesOfBlock`).
--   - `R` is $11100001 \,\|\, 0^{120}$ and `mul X Y` is $X \bullet Y$, SP 800-38D's Algorithm 1 (§6.3), step for step.
--   - `inc32` is $\mathrm{inc}_{32}$ (§6.2): the right-most 32 bits incremented modulo $2^{32}$.
--   - `ghash H Xs` is $\mathrm{GHASH}_H$ (§6.4, Algorithm 2) of the blocks `Xs`: $Y_0 = 0^{128}$, $Y_i = (Y_{i-1} \oplus X_i) \bullet H$. `ghashBytes H bs` cuts a byte string into 16-byte pieces (`chunks16`) first; it is only applied to strings whose length is a multiple of 16.
--   - `zeroPad16 bs` appends the fewest zero bytes, possibly none, that make the length a multiple of 16; `be64 x` is $[x]_{64}$ as 8 bytes, most significant first.
--   - `gctr key ICB X` is $\mathrm{GCTR}_K(ICB, X)$ (§6.5, Algorithm 3) with $\mathrm{CIPH}_K$ = AES under `key`: counter blocks $CB_1 = ICB$, $CB_i = \mathrm{inc}_{32}(CB_{i-1})$, each 16-byte piece XORed with $\mathrm{CIPH}_K(CB_i)$ and a final partial piece with the leading bytes of $\mathrm{CIPH}_K(CB_n)$; the empty string gives the empty string.
--   - `hashKey key` is $H = \mathrm{CIPH}_K(0^{128})$ (§7.1, Step 1). `preCounter key iv` is $J_0$ (Step 2): $IV \,\|\, 0^{31} \,\|\, 1$ when the IV is 12 bytes (96 bits), otherwise $\mathrm{GHASH}_H(IV \,\|\, 0^{s+64} \,\|\, [\mathrm{len}(IV)]_{64})$, written as `zeroPad16 iv ++ (8 zero bytes) ++ be64 (8 |iv|)`.
--   - `tagBlock key iv A C` is $\mathrm{GCTR}_K(J_0, S)$ with $S = \mathrm{GHASH}_H(A \,\|\, 0^v \,\|\, C \,\|\, 0^u \,\|\, [\mathrm{len}(A)]_{64} \,\|\, [\mathrm{len}(C)]_{64})$ (Steps 4–6 before truncation), as 16 bytes.
--   - `gcmAE key iv P A t` is $\mathrm{GCM\text{-}AE}_K(IV, P, A)$ (§7.1, Algorithm 4) with a tag of $t$ bytes: $C = \mathrm{GCTR}_K(\mathrm{inc}_{32}(J_0), P)$ and $T$ the first $t$ bytes of `tagBlock key iv A C`.
--   - `gcmAD key iv C A T t` is $\mathrm{GCM\text{-}AD}_K(IV, C, A, T)$ (§7.2, Algorithm 5): `none` (FAIL) unless $|T| = t$ and $T$ is the first $t$ bytes of `tagBlock key iv A C`, else `some` $P = \mathrm{GCTR}_K(\mathrm{inc}_{32}(J_0), C)$.
--   - `LengthsOk iv P A` is the length requirements of §5.2.1.1 in bytes: $8|P| \le 2^{39} - 256$, $8|A| \le 2^{64} - 1$, $1 \le |iv|$ and $8|iv| \le 2^{64} - 1$.
--
--   **Formalization note.** SP 800-38D, §5.2.1.1, p. 8: “Although GCM is defined on bit strings, the bit lengths of the plaintext, the AAD, and the IV shall all be multiples of 8, so that these values are byte strings.” So every string here is bytes. The standard's tag lengths are 128, 120, 112, 104 and 96 bits, and 64 and 32 for some applications (§5.2.1.2); `gcmAE` and `gcmAD` take any $t$, and the statements use $t \le 16$ bytes, which covers every length OpenSSL's code accepts. Algorithm 5's Step 1 (the length checks, and returning FAIL on a tag of the wrong length) is split: the tag length is checked inside `gcmAD`, the other lengths are the separate predicate `LengthsOk`, which the statements assume where they speak of GCM-AE or GCM-AD. The functions are total: `preCounter` of an empty IV, which the standard excludes, is a value (GHASH of one zero block, the zero block), and `be64` reduces modulo $2^{64}$. Each definition was checked on the test vectors of FIPS 197 (Appendix C.1–C.3) and on 161 AES-GCM vectors of OpenSSL's test suite (`evpciph_aes_common.txt`), all three key sizes, IVs of 1 to 60 bytes, empty and non-empty AAD and plaintext, and rejected tags.
--
--   **Where the standards say it.** FIPS 197, §5.2, p. 17: “KEYEXPANSION() is a routine that is applied to the key to generate 4 ∗ (Nr + 1) words.”, “The first Nk words of the expanded key are the key itself. Every subsequent word w[i] is generated recursively from the preceding word, w[i − 1], and the word Nk positions earlier, w[i − Nk], as follows:”. §5.1, p. 12: “After an initial round key addition (Line 3), the state array is transformed by Nr applications of the round function (Lines 4–12); the final round (Lines 10–12) differs in that the MIXCOLUMNS() transformation is omitted.” SP 800-38D, §6.2, p. 11: “the function increments the right-most s bits of the string, regarded as the binary representation of an integer, modulo $2^s$; the remaining, left-most len(X)-s bits remain unchanged.” §6.3, p. 11: “Let R be the bit string 11100001 || $0^{120}$. Given two blocks X and Y, Algorithm 1 below computes a “product” block, denoted X •Y”. §6.4, p. 12, Algorithm 2: “2. Let $Y_0$ be the “zero block,” $0^{128}$. 3. For i = 1, ..., m, let $Y_i = (Y_{i-1} \oplus X_i) \bullet H$. 4. Return $Y_m$.” §6.5, p. 13: “Algorithm 3 below specifies the GCTR function.” §7.1, p. 15, Algorithm 4, Steps 1–7, and §7.2, p. 17, Algorithm 5, Steps 1–8, as quoted in the milestones on GCM-AE and GCM-AD. §5.2.1.1, p. 8: “len(P) ≤ $2^{39}$-256; len(A) ≤ $2^{64}$-1; 1 ≤ len(IV) ≤ $2^{64}$-1.”
-- source:
--   NIST, Advanced Encryption Standard (AES), FIPS 197, updated May 9, 2023 (https://doi.org/10.6028/NIST.FIPS.197-upd1), §5.1 (Cipher, p. 12) and §5.2 (KeyExpansion, pp. 17–18), and M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), §5.2.1.1 (p. 8), §6 (pp. 10–14), §7 (pp. 14–17)

/-
Reference functions for Debian OpenSSL's AArch64 AES-GCM: AES (FIPS 197, 2023 update) and GCM
(NIST SP 800-38D), written from the standards' text, independently of the Arm64 semantics.
-/

namespace AesGcmDebian

/-! ## FIPS 197: AES

A state or block is a list of 16 bytes in input order; FIPS 197 §3.4 indexes it as `s[r, c] = in[r + 4c]`. -/
namespace Fips197

/-- FIPS 197 Table 4, `SBOX()` (row `x`, column `y` is entry `16x + y`). -/
def sboxTable : List (BitVec 8) := [
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

/-- `SBOX(b)`. -/
def sbox (b : BitVec 8) : BitVec 8 := sboxTable.getD b.toNat 0

/-- `XTIMES(b)` (FIPS 197 §4.2): multiplication by `{02}` modulo `x^8 + x^4 + x^3 + x + 1`. -/
def xtimes (b : BitVec 8) : BitVec 8 := (b <<< 1) ^^^ (if b.msb then 0x1b#8 else 0#8)

/-- Bytewise exclusive or. -/
def xorBytes (a b : List (BitVec 8)) : List (BitVec 8) := List.zipWith (· ^^^ ·) a b

/-- `SUBBYTES()` (§5.1.1). -/
def subBytes (s : List (BitVec 8)) : List (BitVec 8) := s.map sbox

/-- `SHIFTROWS()` (§5.1.2): `s'[r, c] = s[r, (c + r) mod 4]`. -/
def shiftRows (s : List (BitVec 8)) : List (BitVec 8) :=
  (List.range 16).map fun i => s.getD (i % 4 + 4 * ((i / 4 + i % 4) % 4)) 0

/-- `MIXCOLUMNS()` (§5.1.3): `s'[r, c] = {02}·s[r, c] ⊕ {03}·s[r+1, c] ⊕ s[r+2, c] ⊕ s[r+3, c]`,
    row indices modulo 4. -/
def mixColumns (s : List (BitVec 8)) : List (BitVec 8) :=
  (List.range 16).map fun i =>
    let a (k : Nat) : BitVec 8 := s.getD (4 * (i / 4) + (i % 4 + k) % 4) 0
    xtimes (a 0) ^^^ (xtimes (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3

/-- `ROTWORD()` (§5.2). -/
def rotWord (w : List (BitVec 8)) : List (BitVec 8) := w.drop 1 ++ w.take 1

/-- `SUBWORD()` (§5.2). -/
def subWord (w : List (BitVec 8)) : List (BitVec 8) := w.map sbox

/-- `Rcon[j]` (§5.2, Table 5), `j ≥ 1`: the word `[x^(j-1), {00}, {00}, {00}]`. -/
def rcon (j : Nat) : List (BitVec 8) := [((List.range (j - 1)).foldl (fun b _ => xtimes b) 1#8), 0, 0, 0]

/-- `KEYEXPANSION()` (§5.2, Algorithm 2) for a key of `4 Nk` bytes, `Nr = Nk + 6`: the words
    `w[0], …, w[4 Nr + 3]`, each a list of 4 bytes. -/
def keyExpansion (key : List (BitVec 8)) : List (List (BitVec 8)) :=
  let nk := key.length / 4
  let nr := nk + 6
  let w0 := (List.range nk).map fun i => (key.drop (4 * i)).take 4
  (List.range (4 * nr + 4 - nk)).foldl (fun w k =>
    let i := nk + k
    let temp := w.getLastD []
    let temp :=
      if i % nk = 0 then xorBytes (subWord (rotWord temp)) (rcon (i / nk))
      else if 6 < nk ∧ i % nk = 4 then subWord temp
      else temp
    w ++ [xorBytes (w.getD (i - nk) []) temp]) w0

/-- The expanded key as bytes: `w[0] ‖ w[1] ‖ … ‖ w[4 Nr + 3]`. Round key `j` is bytes `16j … 16j+15`. -/
def expandedKey (key : List (BitVec 8)) : List (BitVec 8) := (keyExpansion key).flatten

/-- Number of rounds `Nr` for a key of `len` bytes (Table 3: 10, 12, 14 for 16, 24, 32 bytes). -/
def rounds (len : Nat) : Nat := len / 4 + 6

/-- The key lengths of AES-128, AES-192 and AES-256. -/
def KeyLenOk (len : Nat) : Prop := len = 16 ∨ len = 24 ∨ len = 32

/-- `CIPHER(in, Nr, w)` (§5.1, Algorithm 1) with the round keys given as the bytes `ek`. -/
def cipher (inp : List (BitVec 8)) (nr : Nat) (ek : List (BitVec 8)) : List (BitVec 8) :=
  let rk (j : Nat) := (ek.drop (16 * j)).take 16
  let s := xorBytes inp (rk 0)
  let s := (List.range (nr - 1)).foldl
    (fun s j => xorBytes (mixColumns (shiftRows (subBytes s))) (rk (j + 1))) s
  xorBytes (shiftRows (subBytes s)) (rk nr)

/-- AES encryption of the 16-byte block `inp` under `key` (16, 24 or 32 bytes). -/
def encrypt (key inp : List (BitVec 8)) : List (BitVec 8) :=
  cipher inp (rounds key.length) (expandedKey key)

end Fips197

/-! ## NIST SP 800-38D: the multiplication operation on blocks (§6.3)

A 128-bit block `X = x_0 x_1 … x_127` (as a bit string, §6.1) is represented by the `BitVec 128`
whose most significant bit is `x_0`; bytes map to blocks big-endian (the first byte holds
`x_0 … x_7`). -/
namespace Sp80038D

/-- The block whose bit string is the 16 bytes `bs`, first byte leftmost. -/
def blockOfBytes (bs : List (BitVec 8)) : BitVec 128 :=
  bs.foldl (fun acc b => (acc <<< 8) ||| b.setWidth 128) 0

/-- The 16 bytes of block `v`, leftmost first. -/
def bytesOfBlock (v : BitVec 128) : List (BitVec 8) :=
  (List.range 16).map fun i => v.extractLsb' (8 * (15 - i)) 8

/-- `R = 11100001 ‖ 0^120`. -/
def R : BitVec 128 := 0xe1#128 <<< 120

/-- `X • Y` (§6.3, Algorithm 1): `Z_0 = 0^128`, `V_0 = Y`; for `i = 0 … 127`,
    `Z_{i+1} = Z_i` if `x_i = 0`, else `Z_i ⊕ V_i`; `V_{i+1} = V_i >> 1` if `LSB_1(V_i) = 0`,
    else `(V_i >> 1) ⊕ R`. Returns `Z_128`. -/
def mul (X Y : BitVec 128) : BitVec 128 :=
  ((List.range 128).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
    let (z, v) := zv
    (if X.getMsbD i then z ^^^ v else z,
     if v.getLsbD 0 then (v >>> 1) ^^^ R else v >>> 1)) (0, Y)).1


/-- `inc_32(X)` (§6.2): the right-most 32 bits of `X`, as an integer, incremented modulo `2^32`;
    the left-most 96 bits unchanged. -/
def inc32 (X : BitVec 128) : BitVec 128 :=
  (X &&& ~~~(0xffffffff#128)) ||| ((X + 1) &&& 0xffffffff#128)

/-- A byte string cut into pieces of 16 bytes, in order; the last piece may be shorter. -/
def chunks16 (bs : List (BitVec 8)) : List (List (BitVec 8)) :=
  (List.range ((bs.length + 15) / 16)).map fun i => (bs.drop (16 * i)).take 16

/-- `GHASH_H(X)` (§6.4, Algorithm 2) of `X = X_1 ‖ … ‖ X_m`, the blocks given as a list:
    `Y_0 = 0^128`, `Y_i = (Y_{i-1} ⊕ X_i) • H`, result `Y_m`. -/
def ghash (H : BitVec 128) (X : List (BitVec 128)) : BitVec 128 :=
  X.foldl (fun Y Xi => mul (Y ^^^ Xi) H) 0

/-- `GHASH_H` of a byte string whose length is a multiple of 16. -/
def ghashBytes (H : BitVec 128) (bs : List (BitVec 8)) : BitVec 128 :=
  ghash H ((chunks16 bs).map blockOfBytes)

/-- The byte string `bs` followed by the fewest zero bytes, possibly none, that make its length a
    multiple of 16. -/
def zeroPad16 (bs : List (BitVec 8)) : List (BitVec 8) :=
  bs ++ List.replicate ((16 - bs.length % 16) % 16) 0

/-- `[x]_64` (§6.1) as 8 bytes, most significant first. -/
def be64 (x : Nat) : List (BitVec 8) :=
  (List.range 8).map fun i => BitVec.ofNat 8 (x / 256 ^ (7 - i))

/-- `GCTR_K(ICB, X)` (§6.5, Algorithm 3) for a byte string `X`, with `CIPH_K` = AES under `key`:
    `CB_1 = ICB`, `CB_i = inc_32(CB_{i-1})`, `Y_i = X_i ⊕ CIPH_K(CB_i)`, the last (possibly partial)
    piece XORed with the leading bytes of `CIPH_K(CB_n)`. The empty string gives the empty string. -/
def gctr (key : List (BitVec 8)) (icb : BitVec 128) (X : List (BitVec 8)) : List (BitVec 8) :=
  ((chunks16 X).foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
    (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt key (bytesOfBlock acc.2)), inc32 acc.2))
    ([], icb)).1

/-- `H = CIPH_K(0^128)` (§7.1, Step 1). -/
def hashKey (key : List (BitVec 8)) : BitVec 128 :=
  blockOfBytes (Fips197.encrypt key (List.replicate 16 0))

/-- The pre-counter block `J_0` (§7.1, Step 2): `IV ‖ 0^31 ‖ 1` if `len(IV) = 96`, else
    `GHASH_H(IV ‖ 0^(s+64) ‖ [len(IV)]_64)` with `s` the zero padding of `IV` to a multiple of 128
    bits. Lengths in bits are 8 times lengths in bytes. -/
def preCounter (key iv : List (BitVec 8)) : BitVec 128 :=
  if iv.length = 12 then blockOfBytes (iv ++ [0, 0, 0, 1])
  else ghashBytes (hashKey key) (zeroPad16 iv ++ List.replicate 8 0 ++ be64 (8 * iv.length))

/-- `S` and the full tag block `GCTR_K(J_0, S)` (§7.1, Steps 4–6, before truncation) for AAD `A`
    and ciphertext `C`. -/
def tagBlock (key iv A C : List (BitVec 8)) : List (BitVec 8) :=
  let S := ghashBytes (hashKey key)
    (zeroPad16 A ++ zeroPad16 C ++ be64 (8 * A.length) ++ be64 (8 * C.length))
  gctr key (preCounter key iv) (bytesOfBlock S)

/-- `GCM-AE_K(IV, P, A)` (§7.1, Algorithm 4) with tag length `t` bytes (`t ≤ 16`):
    `C = GCTR_K(inc_32(J_0), P)` and `T = MSB_t(GCTR_K(J_0, S))`. -/
def gcmAE (key iv P A : List (BitVec 8)) (t : Nat) : List (BitVec 8) × List (BitVec 8) :=
  let C := gctr key (inc32 (preCounter key iv)) P
  (C, (tagBlock key iv A C).take t)

/-- `GCM-AD_K(IV, C, A, T)` (§7.2, Algorithm 5) with tag length `t` bytes: `none` (FAIL) if
    `len(T) ≠ t` or the recomputed tag `T'` differs from `T`, else `P = GCTR_K(inc_32(J_0), C)`.
    The length limits of Step 1 are the separate predicate `LengthsOk`. -/
def gcmAD (key iv C A T : List (BitVec 8)) (t : Nat) : Option (List (BitVec 8)) :=
  if T.length = t ∧ (tagBlock key iv A C).take t = T then
    some (gctr key (inc32 (preCounter key iv)) C)
  else none

/-- The length requirements of §5.2.1.1 in bytes: `len(P) ≤ 2^39 − 256`, `len(A) ≤ 2^64 − 1`,
    `1 ≤ len(IV) ≤ 2^64 − 1` (bits). -/
def LengthsOk (iv P A : List (BitVec 8)) : Prop :=
  8 * P.length ≤ 2 ^ 39 - 256 ∧ 8 * A.length ≤ 2 ^ 64 - 1 ∧ 1 ≤ iv.length ∧ 8 * iv.length ≤ 2 ^ 64 - 1

end Sp80038D

end AesGcmDebian


