-- Prove2me | Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
-- name    : AesGcmDebianAll_Math
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T00:01:52.522585+00:00
-- url     : https://prove2.me/theorems/6f9e564d-8fcb-5ab5-a7f6-8ad117880ca2
-- title:
--   The 4-bit table GHASH and the T-table AES of OpenSSL's C code, as functions
-- statement:
--   Two table methods of OpenSSL's C code written as Lean functions, operation for operation, for the mathematics milestones that link them to the standards.
--   - `rem4bit` is the table `rem_4bit` of `crypto/modes/gcm128.c` (lines 161–166, `PACK(s) = s << 48` on a 64-bit `size_t`); `table4 H i` is entry $i$ of the table `gcm_init_4bit` builds, $P_i \bullet H$ as two 64-bit halves; `shoupStep` is one step of the loop of `gcm_gmult_4bit` (lines 182–211); `gmult4Ref T xi` is `gcm_gmult_4bit` on the 16 bytes $xi$, nibbles from the low nibble of byte 15 to the high nibble of byte 0.
--   - `te0`–`te3` are the tables `Te0`–`Te3` of `crypto/aes/aes_core.c`, defined from the S-box (`te0[x]` $= (\{02\}S, S, S, \{03\}S)$, the others its byte rotations) rather than copied; `rkWord key i` is `rk[i]`, word $i$ of FIPS 197's expanded key read most significant byte first; `tRound` and `tLast` are the full and last rounds of `AES_encrypt` (lines 3265–3299); `tEncrypt key inp` is `AES_encrypt` with $Nr - 1$ full rounds.
--
--   **Checked by evaluation.** `te0` agrees with the printed `Te0` (`0xc66363a5, 0xf87c7c84, 0xee777799`); `gmult4Ref (table4 H) xi` equals `mul (blockOfBytes xi) H`, and `tEncrypt` equals `Fips197.encrypt` (FIPS 197 Appendix C.1 included), on the inputs we evaluated before publishing (a test, not a proof; the milestones on `tEncrypt` and `gmult4Ref` state these equalities in general).
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/gcm128.c lines 80–245 (rem_4bit, gcm_init_4bit, gcm_gmult_4bit) and crypto/aes/aes_core.c lines 3173–3300 (AES_encrypt, the T-table code)

import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref

/-!
# Two table methods of OpenSSL's C code, as functions

`gcm_gmult_4bit` (`crypto/modes/gcm128.c`) multiplies a GCM block by the hash subkey with a
16-entry table of multiples of the subkey and the 16-entry reduction table `rem_4bit`, four bits at a
time (Shoup's method). `AES_encrypt` (`crypto/aes/aes_core.c`, the T-table code compiled when
`AES_ASM` is not defined) computes the AES rounds with four 256-entry tables `Te0`–`Te3`. Here each
is written as a Lean function, operation for operation as the C does it. The reference functions
(SP 800-38D's multiplication `•`, FIPS 197's `CIPHER`) are those of bundle `AesGcmDebian_Ref`.
-/

namespace AesGcmDebianAll

open AesGcmDebian Fips197 Sp80038D

/-! ## The 4-bit table method of `gcm_gmult_4bit` -/

/-- OpenSSL's `rem_4bit` table: `PACK(s) = s << 48` for the sixteen constants
`0x0000, 0x1C20, 0x3840, 0x2460, 0x7080, 0x6CA0, 0x48C0, 0x54E0, 0xE100, 0xFD20, 0xD940, 0xC560,
0x9180, 0x8DA0, 0xA9C0, 0xB5E0`. -/
def rem4bit : List (BitVec 64) :=
  [0x0000, 0x1C20, 0x3840, 0x2460, 0x7080, 0x6CA0, 0x48C0, 0x54E0,
   0xE100, 0xFD20, 0xD940, 0xC560, 0x9180, 0x8DA0, 0xA9C0, 0xB5E0].map
    fun s => BitVec.ofNat 64 s <<< 48

/-- Entry `i` of the table `gcm_init_4bit` builds for the hash subkey `H`, as the pair
`(hi, lo)` of 64-bit halves: the block `P_i • H`, `P_i` the block whose first four bits are the
bits of `i`, most significant first. -/
def table4 (H : BitVec 128) (i : Nat) : BitVec 64 × BitVec 64 :=
  let v := mul (BitVec.ofNat 128 i <<< 124) H
  (v.extractLsb' 64 64, v.extractLsb' 0 64)

/-- One step of the loop of `gcm_gmult_4bit` with table `T` and nibble `n`: shift `Z` right by four
bits, fold the four bits shifted out back in with `rem_4bit` (into the high half), and add `T[n]`. -/
def shoupStep (T : Nat → BitVec 64 × BitVec 64) (Z : BitVec 64 × BitVec 64) (n : Nat) :
    BitVec 64 × BitVec 64 :=
  let rem := (Z.2 &&& 0xf#64).toNat
  let lo := (Z.1 <<< 60) ||| (Z.2 >>> 4)
  let hi := (Z.1 >>> 4) ^^^ rem4bit.getD rem 0
  (hi ^^^ (T n).1, lo ^^^ (T n).2)

/-- `gcm_gmult_4bit` on the 16 bytes `xi` with table `T`, as a 128-bit block (the bytes it stores,
read big-endian): `Z = T[low nibble of xi[15]]`, then `shoupStep` with the high nibble of `xi[15]`,
the low and high nibbles of `xi[14]`, …, of `xi[0]`; the result is `Z.hi ‖ Z.lo`. -/
def gmult4Ref (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8)) : BitVec 128 :=
  let b (i : Nat) : Nat := (xi.getD i 0).toNat
  let ns : List Nat := (List.range 16).reverse.flatMap fun i => [b i % 16, b i / 16]
  let Z := (ns.drop 1).foldl (shoupStep T) (T (ns.headD 0))
  Z.1 ++ Z.2

/-! ## The T-table rounds of `AES_encrypt` -/

/-- The four bytes `a`, `b`, `c`, `d` as a 32-bit word, `a` most significant. -/
def word4 (a b c d : BitVec 8) : BitVec 32 := a ++ b ++ c ++ d

/-- `Te0[x]`: the word `({02}·S, S, S, {03}·S)` for `S = SBOX(x)`. -/
def te0 (x : Nat) : BitVec 32 :=
  let s := sbox (BitVec.ofNat 8 x)
  word4 (xtimes s) s s (xtimes s ^^^ s)

/-- `Te1[x] = ({03}·S, {02}·S, S, S)`. -/
def te1 (x : Nat) : BitVec 32 :=
  let s := sbox (BitVec.ofNat 8 x)
  word4 (xtimes s ^^^ s) (xtimes s) s s

/-- `Te2[x] = (S, {03}·S, {02}·S, S)`. -/
def te2 (x : Nat) : BitVec 32 :=
  let s := sbox (BitVec.ofNat 8 x)
  word4 s (xtimes s ^^^ s) (xtimes s) s

/-- `Te3[x] = (S, S, {03}·S, {02}·S)`. -/
def te3 (x : Nat) : BitVec 32 :=
  let s := sbox (BitVec.ofNat 8 x)
  word4 s s (xtimes s ^^^ s) (xtimes s)

/-- Byte `k` of the word `w`, counting from the most significant (`k = 0`) as an index. -/
def byteOf (w : BitVec 32) (k : Nat) : Nat := (w >>> (24 - 8 * k)).toNat % 256

/-- Word `i` of the AES key schedule of `key` as `AES_set_encrypt_key` holds it (`rk[i]`): bytes
`4i … 4i+3` of FIPS 197's expanded key, most significant first. -/
def rkWord (key : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  let ek := expandedKey key
  word4 (ek.getD (4 * i) 0) (ek.getD (4 * i + 1) 0) (ek.getD (4 * i + 2) 0) (ek.getD (4 * i + 3) 0)

/-- One full T-table round of `AES_encrypt`: from the words `s₀ … s₃` and the round-key words
`k₀ … k₃`, `t_j = Te0[s_j >> 24] ⊕ Te1[(s_{j+1} >> 16) & 0xff] ⊕ Te2[(s_{j+2} >> 8) & 0xff] ⊕
Te3[s_{j+3} & 0xff] ⊕ k_j`, indices modulo 4. -/
def tRound (s : List (BitVec 32)) (k : Nat → BitVec 32) : List (BitVec 32) :=
  (List.range 4).map fun j =>
    te0 (byteOf (s.getD j 0) 0) ^^^ te1 (byteOf (s.getD ((j + 1) % 4) 0) 1) ^^^
      te2 (byteOf (s.getD ((j + 2) % 4) 0) 2) ^^^ te3 (byteOf (s.getD ((j + 3) % 4) 0) 3) ^^^ k j

/-- The last round of `AES_encrypt`: `s_j = (Te2[t_j >> 24] & 0xff000000) ⊕
(Te3[(t_{j+1} >> 16) & 0xff] & 0x00ff0000) ⊕ (Te0[(t_{j+2} >> 8) & 0xff] & 0x0000ff00) ⊕
(Te1[t_{j+3} & 0xff] & 0x000000ff) ⊕ k_j`. -/
def tLast (t : List (BitVec 32)) (k : Nat → BitVec 32) : List (BitVec 32) :=
  (List.range 4).map fun j =>
    (te2 (byteOf (t.getD j 0) 0) &&& 0xff000000#32) ^^^
      (te3 (byteOf (t.getD ((j + 1) % 4) 0) 1) &&& 0x00ff0000#32) ^^^
      (te0 (byteOf (t.getD ((j + 2) % 4) 0) 2) &&& 0x0000ff00#32) ^^^
      (te1 (byteOf (t.getD ((j + 3) % 4) 0) 3) &&& 0x000000ff#32) ^^^ k j

/-- `AES_encrypt` of the 16 bytes `inp` under `key` as the T-table code computes it: the words of
`inp` (`GETU32`) XOR the round-key words `rk[0..3]`, then `Nr − 1` full rounds (`tRound`) with
`rk[4r..4r+3]` for round `r`, then the last round (`tLast`) with `rk[4Nr..4Nr+3]`, stored most
significant byte first (`PUTU32`). -/
def tEncrypt (key inp : List (BitVec 8)) : List (BitVec 8) :=
  let nr := rounds key.length
  let rk := rkWord key
  let s0 := (List.range 4).map fun j =>
    word4 (inp.getD (4 * j) 0) (inp.getD (4 * j + 1) 0) (inp.getD (4 * j + 2) 0) (inp.getD (4 * j + 3) 0) ^^^
      rk j
  let s := (List.range (nr - 1)).foldl (fun s r => tRound s fun j => rk (4 * (r + 1) + j)) s0
  (tLast s fun j => rk (4 * nr + j)).flatMap fun w =>
    [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8]

end AesGcmDebianAll


