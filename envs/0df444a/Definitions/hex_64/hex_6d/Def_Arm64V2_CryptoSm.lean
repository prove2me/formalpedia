-- Prove2me | Definitions.hex_64.hex_6d.Def_Arm64V2_CryptoSm
-- name    : Arm64V2_CryptoSm
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:14:37.399699+00:00
-- url     : https://prove2.me/theorems/646dfc74-ae73-5f36-92ba-bfdc7a55d29e
-- title:
--   Arm64 semantics v2 — Arm64.V2.cryptoSm: the SM3 and SM4 instructions (FEAT_SM3, FEAT_SM4)
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_CryptoSm.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_CryptoSm.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_CryptoSm.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_b5.hex_0f.Def_Arm64V2_Ext
public import Definitions.hex_f3.hex_f8.Def_Arm64V2_BaseReqs

/-!
# `Arm64.V2.cryptoSm`: the SM3 and SM4 instructions (FEAT_SM3, FEAT_SM4)

The nine Advanced SIMD instructions of the Chinese hash SM3 (GB/T 32905) and block cipher SM4
(GB/T 32907). Semantics follow the ASL of the Arm ARM (DDI 0487, section C7.2, the instruction pages
`SM3PARTW1`, `SM3PARTW2`, `SM3SS1`, `SM3TT1A`, `SM3TT1B`, `SM3TT2A`, `SM3TT2B`, `SM4E`, `SM4EKEY`).
All of them read and write whole 128-bit registers (`.4S` arrangement only); lane `i` is
`Elem[V, i, 32]`, bits `32*i+31 : 32*i`.

Encodings (top-level group "Data Processing -- Scalar Floating-Point and Advanced SIMD"):

| class (Arm ARM C4.1.96) | pattern | v1 (`Arm64.decode`) | here |
|---|---|---|---|
| Cryptographic three-register, imm2 | `11001110 010 Rm 10 imm2 opcode Rn Rd` | none | all four opcodes: `SM3TT1A/1B/2A/2B` |
| Cryptographic three-register SHA 512 | `11001110 011 Rm 1 O 00 opcode Rn Rd` | `O = 0` (`SHA512H/H2/SU1`, `RAX1`) | `O = 1`: opcode 00 `SM3PARTW1`, 01 `SM3PARTW2`, 10 `SM4EKEY`; 11 unallocated |
| Cryptographic four-register | `11001110 0 Op0 Rm 0 Ra Rn Rd` | `Op0 = 00, 01` (`EOR3`, `BCAX`) | `Op0 = 10` `SM3SS1`; 11 unallocated |
| Cryptographic two-register SHA 512 | `11001110 11000000 100000 opcode Rn Rd` | opcode 00 (`SHA512SU0`) | opcode 01 `SM4E`; 10, 11 unallocated |

So the decoder below takes exactly the allocated encodings of these classes that v1 rejects; it
covers the four classes completely together with v1.

Capability bits: `SM3*` need `HWCAP_SM3` (FEAT_SM3), `SM4E`/`SM4EKEY` need `HWCAP_SM4` (FEAT_SM4);
both on top of `fpsimd`. No instruction here reads or writes `FPCR`/`FPSR`, and none can fault, so
there is no `.Exception` case.
-/

@[expose] public section

namespace Arm64.V2

namespace CryptoSm

/-- Syntax of the SM3/SM4 instructions. Register fields are the 5-bit `Rd`, `Rn`, `Rm`, `Ra`. -/
inductive Instr where
  /-- `SM3PARTW1 Vd.4S, Vn.4S, Vm.4S`. -/
  | sm3partw1 (rm rn rd : VReg)
  /-- `SM3PARTW2 Vd.4S, Vn.4S, Vm.4S`. -/
  | sm3partw2 (rm rn rd : VReg)
  /-- `SM3SS1 Vd.4S, Vn.4S, Vm.4S, Va.4S`. -/
  | sm3ss1 (rm ra rn rd : VReg)
  /-- `SM3TT1A`/`SM3TT1B`/`SM3TT2A`/`SM3TT2B Vd.4S, Vn.4S, Vm.S[imm2]` for
  `opcode = 00, 01, 10, 11`. -/
  | sm3tt (opcode : BitVec 2) (imm2 : BitVec 2) (rm rn rd : VReg)
  /-- `SM4E Vd.4S, Vn.4S`. -/
  | sm4e (rn rd : VReg)
  /-- `SM4EKEY Vd.4S, Vn.4S, Vm.4S`. -/
  | sm4ekey (rm rn rd : VReg)
  deriving DecidableEq, Repr

/-- Decode an SM3/SM4 instruction word (see the table in the module docstring). Every other word,
including the unallocated encodings of the four classes, is `none`. -/
def decode (w : BitVec 32) : Option Instr :=
  let rd : VReg := w.extractLsb' 0 5
  let rn : VReg := w.extractLsb' 5 5
  let ra : VReg := w.extractLsb' 10 5
  let rm : VReg := w.extractLsb' 16 5
  let opcode : BitVec 2 := w.extractLsb' 10 2
  -- Cryptographic three-register, imm2: `11001110 010 Rm 10 imm2 opcode Rn Rd`.
  if (w &&& 0xffe0c000#32) == 0xce408000#32 then
    some (.sm3tt opcode (w.extractLsb' 12 2) rm rn rd)
  -- Cryptographic three-register SHA 512 with `O = 1`: `11001110 011 Rm 1 1 00 opcode Rn Rd`.
  else if (w &&& 0xffe0f000#32) == 0xce60c000#32 then
    if opcode == 0#2 then some (.sm3partw1 rm rn rd)
    else if opcode == 1#2 then some (.sm3partw2 rm rn rd)
    else if opcode == 2#2 then some (.sm4ekey rm rn rd)
    else none
  -- Cryptographic four-register with `Op0 = 10`: `11001110 0 10 Rm 0 Ra Rn Rd`.
  else if (w &&& 0xffe08000#32) == 0xce400000#32 then
    some (.sm3ss1 rm ra rn rd)
  -- Cryptographic two-register SHA 512 with opcode `01`: `11001110 11000000 100001 Rn Rd`.
  else if (w &&& 0xfffffc00#32) == 0xcec08400#32 then
    some (.sm4e rn rd)
  else none

/-- `Elem[v, i, 32]`. -/
def lane (v : BitVec 128) (i : Nat) : BitVec 32 := v.extractLsb' (32 * i) 32

/-- The 128-bit vector with lanes `l3 : l2 : l1 : l0` (lane 3 in bits `127:96`). -/
def ofLanes (l3 l2 l1 l0 : BitVec 32) : BitVec 128 := l3 ++ l2 ++ l1 ++ l0

/-! ## SM3 -/

/-- `SM3PARTW1` (ASL):
```
result<95:0> = (Vd EOR Vn)<95:0> EOR (ROL(Vm<127:96>,15):ROL(Vm<95:64>,15):ROL(Vm<63:32>,15));
for i = 0 to 3
    if i == 3 then
        result<127:96> = (Vd EOR Vn)<127:96> EOR ROL(result<31:0>,15);
    result<(32*i)+31:(32*i)> = result<(32*i)+31:(32*i)> EOR ROL(result<(32*i)+31:(32*i)>,15)
                                 EOR ROL(result<(32*i)+31:(32*i)>,23);
```
Lane 3 uses lane 0 after its update in iteration 0. -/
def sm3partw1 (vd vn vm : BitVec 128) : BitVec 128 :=
  let x := vd ^^^ vn
  let p1 (t : BitVec 32) : BitVec 32 := t ^^^ t.rotateLeft 15 ^^^ t.rotateLeft 23
  let r0 := p1 (lane x 0 ^^^ (lane vm 1).rotateLeft 15)
  let r1 := p1 (lane x 1 ^^^ (lane vm 2).rotateLeft 15)
  let r2 := p1 (lane x 2 ^^^ (lane vm 3).rotateLeft 15)
  let r3 := p1 (lane x 3 ^^^ r0.rotateLeft 15)
  ofLanes r3 r2 r1 r0

/-- `SM3PARTW2` (ASL):
```
tmp<127:0> = Vn EOR (ROL(Vm<127:96>,7):ROL(Vm<95:64>,7):ROL(Vm<63:32>,7):ROL(Vm<31:0>,7));
result<127:0> = Vd<127:0> EOR tmp<127:0>;
tmp2 = ROL(tmp<31:0>,15);
tmp2 = tmp2 EOR ROL(tmp2,15) EOR ROL(tmp2,23);
result<127:96> = result<127:96> EOR tmp2;
``` -/
def sm3partw2 (vd vn vm : BitVec 128) : BitVec 128 :=
  let tmp (i : Nat) : BitVec 32 := lane vn i ^^^ (lane vm i).rotateLeft 7
  let t := (tmp 0).rotateLeft 15
  let tmp2 := t ^^^ t.rotateLeft 15 ^^^ t.rotateLeft 23
  ofLanes (lane vd 3 ^^^ tmp 3 ^^^ tmp2) (lane vd 2 ^^^ tmp 2) (lane vd 1 ^^^ tmp 1)
    (lane vd 0 ^^^ tmp 0)

/-- `SM3SS1` (ASL):
```
Vd<127:96> = ROL((ROL(Vn<127:96>,12) + Vm<127:96> + Va<127:96>), 7);
Vd<95:0> = Zeros();
``` -/
def sm3ss1 (vn vm va : BitVec 128) : BitVec 128 :=
  ofLanes (((lane vn 3).rotateLeft 12 + lane vm 3 + lane va 3).rotateLeft 7) 0#32 0#32 0#32

/-- `SM3TT1A`, `SM3TT1B`, `SM3TT2A`, `SM3TT2B` (`opcode = 00, 01, 10, 11`), with `i = UInt(imm2)`.
ASL of `SM3TT1A` (`SM3TT1B` replaces the first `TT1` by
`(Vd<127:96> AND Vd<63:32>) OR (Vd<127:96> AND Vd<95:64>) OR (Vd<63:32> AND Vd<95:64>)`):
```
WjPrime = Elem[Vm,i,32];
SS2 = Vn<127:96> EOR ROL(Vd<127:96>,12);
TT1 = Vd<63:32> EOR (Vd<127:96> EOR Vd<95:64>);
TT1 = (TT1 + Vd<31:0> + SS2 + WjPrime)<31:0>;
result<31:0> = Vd<63:32>;
result<63:32> = ROL(Vd<95:64>,9);
result<95:64> = Vd<127:96>;
result<127:96> = TT1;
```
ASL of `SM3TT2A` (`SM3TT2B` replaces the first `TT2` by
`(Vd<127:96> AND Vd<95:64>) OR (NOT(Vd<127:96>) AND Vd<63:32>)`):
```
Wj = Elem[Vm,i,32];
TT2 = Vd<63:32> EOR (Vd<127:96> EOR Vd<95:64>);
TT2 = (TT2 + Vd<31:0> + Vn<127:96> + Wj)<31:0>;
result<31:0> = Vd<63:32>;
result<63:32> = ROL(Vd<95:64>,19);
result<95:64> = Vd<127:96>;
result<127:96> = TT2 EOR ROL(TT2,9) EOR ROL(TT2,17);
``` -/
def sm3tt (opcode imm2 : BitVec 2) (vd vn vm : BitVec 128) : BitVec 128 :=
  let d3 := lane vd 3
  let d2 := lane vd 2
  let d1 := lane vd 1
  let d0 := lane vd 0
  let w := lane vm imm2.toNat
  if opcode == 0#2 || opcode == 1#2 then
    let ss2 := lane vn 3 ^^^ d3.rotateLeft 12
    let f :=
      if opcode == 0#2 then d1 ^^^ (d3 ^^^ d2)
      else (d3 &&& d1) ||| (d3 &&& d2) ||| (d1 &&& d2)
    let tt1 := f + d0 + ss2 + w
    ofLanes tt1 d3 (d2.rotateLeft 9) d1
  else
    let g :=
      if opcode == 2#2 then d1 ^^^ (d3 ^^^ d2)
      else (d3 &&& d2) ||| (~~~d3 &&& d1)
    let tt2 := g + d0 + lane vn 3 + w
    ofLanes (tt2 ^^^ tt2.rotateLeft 9 ^^^ tt2.rotateLeft 17) d3 (d2.rotateLeft 19) d1

/-! ## SM4 -/

/-- The SM4 S-box (GB/T 32907 section 6.2; the ASL function `Sbox` of the `SM4E`/`SM4EKEY` pages,
whose `sboxstring` lists entry 0 in its most significant byte). Entry `i` is `Sbox(i)`.
The table equals the one in Debian's `libcrypto.so.3` and `libgcrypt.so.20`. -/
def sm4SBoxTable : Array UInt8 := #[
  0xd6, 0x90, 0xe9, 0xfe, 0xcc, 0xe1, 0x3d, 0xb7, 0x16, 0xb6, 0x14, 0xc2, 0x28, 0xfb, 0x2c, 0x05,
  0x2b, 0x67, 0x9a, 0x76, 0x2a, 0xbe, 0x04, 0xc3, 0xaa, 0x44, 0x13, 0x26, 0x49, 0x86, 0x06, 0x99,
  0x9c, 0x42, 0x50, 0xf4, 0x91, 0xef, 0x98, 0x7a, 0x33, 0x54, 0x0b, 0x43, 0xed, 0xcf, 0xac, 0x62,
  0xe4, 0xb3, 0x1c, 0xa9, 0xc9, 0x08, 0xe8, 0x95, 0x80, 0xdf, 0x94, 0xfa, 0x75, 0x8f, 0x3f, 0xa6,
  0x47, 0x07, 0xa7, 0xfc, 0xf3, 0x73, 0x17, 0xba, 0x83, 0x59, 0x3c, 0x19, 0xe6, 0x85, 0x4f, 0xa8,
  0x68, 0x6b, 0x81, 0xb2, 0x71, 0x64, 0xda, 0x8b, 0xf8, 0xeb, 0x0f, 0x4b, 0x70, 0x56, 0x9d, 0x35,
  0x1e, 0x24, 0x0e, 0x5e, 0x63, 0x58, 0xd1, 0xa2, 0x25, 0x22, 0x7c, 0x3b, 0x01, 0x21, 0x78, 0x87,
  0xd4, 0x00, 0x46, 0x57, 0x9f, 0xd3, 0x27, 0x52, 0x4c, 0x36, 0x02, 0xe7, 0xa0, 0xc4, 0xc8, 0x9e,
  0xea, 0xbf, 0x8a, 0xd2, 0x40, 0xc7, 0x38, 0xb5, 0xa3, 0xf7, 0xf2, 0xce, 0xf9, 0x61, 0x15, 0xa1,
  0xe0, 0xae, 0x5d, 0xa4, 0x9b, 0x34, 0x1a, 0x55, 0xad, 0x93, 0x32, 0x30, 0xf5, 0x8c, 0xb1, 0xe3,
  0x1d, 0xf6, 0xe2, 0x2e, 0x82, 0x66, 0xca, 0x60, 0xc0, 0x29, 0x23, 0xab, 0x0d, 0x53, 0x4e, 0x6f,
  0xd5, 0xdb, 0x37, 0x45, 0xde, 0xfd, 0x8e, 0x2f, 0x03, 0xff, 0x6a, 0x72, 0x6d, 0x6c, 0x5b, 0x51,
  0x8d, 0x1b, 0xaf, 0x92, 0xbb, 0xdd, 0xbc, 0x7f, 0x11, 0xd9, 0x5c, 0x41, 0x1f, 0x10, 0x5a, 0xd8,
  0x0a, 0xc1, 0x31, 0x88, 0xa5, 0xcd, 0x7b, 0xbd, 0x2d, 0x74, 0xd0, 0x12, 0xb8, 0xe5, 0xb4, 0xb0,
  0x89, 0x69, 0x97, 0x4a, 0x0c, 0x96, 0x77, 0x7e, 0x65, 0xb9, 0xf1, 0x09, 0xc5, 0x6e, 0xc6, 0x84,
  0x18, 0xf0, 0x7d, 0xec, 0x3a, 0xdc, 0x4d, 0x20, 0x79, 0xee, 0x5f, 0x3e, 0xd7, 0xcb, 0x39, 0x48]

/-- `Sbox(b)`. (The table has 256 entries, so the default is never used.) -/
def sm4Sbox (b : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (sm4SBoxTable.getD b.toNat 0).toNat

/-- `Elem[x, i, 8] = Sbox(Elem[x, i, 8])` for `i = 0 to 3`. -/
def sm4SubWord (x : BitVec 32) : BitVec 32 :=
  sm4Sbox (x.extractLsb' 24 8) ++ sm4Sbox (x.extractLsb' 16 8) ++ sm4Sbox (x.extractLsb' 8 8)
    ++ sm4Sbox (x.extractLsb' 0 8)

/-- The four rounds shared by `SM4E` and `SM4EKEY`, with linear map `lin` (ASL):
```
for index = 0 to 3
    roundkey = Elem[keys,index,32];
    intval = roundresult<127:96> EOR roundresult<95:64> EOR roundresult<63:32> EOR roundkey;
    for i = 0 to 3
        Elem[intval,i,8] = Sbox(Elem[intval,i,8]);
    intval = lin(intval);
    intval = intval EOR roundresult<31:0>;
    roundresult<31:0> = roundresult<63:32>;
    roundresult<63:32> = roundresult<95:64>;
    roundresult<95:64> = roundresult<127:96>;
    roundresult<127:96> = intval;
``` -/
def sm4Rounds (lin : BitVec 32 → BitVec 32) (state keys : BitVec 128) : BitVec 128 :=
  (List.range 4).foldl (fun r index =>
    let t := sm4SubWord (lane r 3 ^^^ lane r 2 ^^^ lane r 1 ^^^ lane keys index)
    ofLanes (lin t ^^^ lane r 0) (lane r 3) (lane r 2) (lane r 1)) state

/-- `SM4E Vd.4S, Vn.4S`: four encryption rounds on `roundresult = V[d]` with round keys
`Elem[Vn, index, 32]`; `intval = intval EOR ROL(intval,2) EOR ROL(intval,10) EOR ROL(intval,18)
EOR ROL(intval,24)`. -/
def sm4e (vd vn : BitVec 128) : BitVec 128 :=
  sm4Rounds (fun t => t ^^^ t.rotateLeft 2 ^^^ t.rotateLeft 10 ^^^ t.rotateLeft 18 ^^^ t.rotateLeft 24)
    vd vn

/-- `SM4EKEY Vd.4S, Vn.4S, Vm.4S`: four key-schedule rounds on `roundresult = V[n]` with constants
`Elem[Vm, index, 32]`; `intval = intval EOR ROL(intval,13) EOR ROL(intval,23)`. -/
def sm4ekey (vn vm : BitVec 128) : BitVec 128 :=
  sm4Rounds (fun t => t ^^^ t.rotateLeft 13 ^^^ t.rotateLeft 23) vn vm

/-! ## The extension -/

/-- Capability bits: `HWCAP_SM3` for the SM3 instructions (FEAT_SM3), `HWCAP_SM4` for `SM4E` and
`SM4EKEY` (FEAT_SM4), each on top of `fpsimd`. -/
def reqs : Instr → List HwcapBit
  | .sm3partw1 .. | .sm3partw2 .. | .sm3ss1 .. | .sm3tt .. => fpsimd ++ [Hwcap.SM3]
  | .sm4e .. | .sm4ekey .. => fpsimd ++ [Hwcap.SM4]

/-- Execute an SM3/SM4 instruction: `V[d] = result` (all 128 bits), then advance `pc`. -/
def exec (i : Instr) (s : State) : State :=
  let r := s.readVReg128
  let result : VReg × BitVec 128 :=
    match i with
    | .sm3partw1 rm rn rd => (rd, sm3partw1 (r rd) (r rn) (r rm))
    | .sm3partw2 rm rn rd => (rd, sm3partw2 (r rd) (r rn) (r rm))
    | .sm3ss1 rm ra rn rd => (rd, sm3ss1 (r rn) (r rm) (r ra))
    | .sm3tt opcode imm2 rm rn rd => (rd, sm3tt opcode imm2 (r rd) (r rn) (r rm))
    | .sm4e rn rd => (rd, sm4e (r rd) (r rn))
    | .sm4ekey rm rn rd => (rd, sm4ekey (r rn) (r rm))
  (s.writeVReg128 result.1 result.2).advancePC

end CryptoSm

/-- The SM3/SM4 extension. -/
def cryptoSm : Ext where
  Instr := CryptoSm.Instr
  decode := CryptoSm.decode
  reqs := CryptoSm.reqs
  exec := CryptoSm.exec

end Arm64.V2


