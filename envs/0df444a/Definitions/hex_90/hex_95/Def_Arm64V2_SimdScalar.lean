-- Prove2me | Definitions.hex_90.hex_95.Def_Arm64V2_SimdScalar
-- name    : Arm64V2_SimdScalar
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:15:34.333835+00:00
-- url     : https://prove2.me/theorems/90955b61-6cf9-5c17-acfb-22003224f1c2
-- title:
--   Arm64 semantics v2 — Arm64.V2.simdScalar: Advanced SIMD scalar instructions
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_SimdScalar.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_SimdScalar.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_SimdScalar.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_b5.hex_0f.Def_Arm64V2_Ext
public import Definitions.hex_f3.hex_f8.Def_Arm64V2_BaseReqs

/-!
# `Arm64.V2.simdScalar`: Advanced SIMD scalar instructions

The Arm ARM (DDI 0487) encoding classes, all with `op0 = 01` (bits 31:30) and bits 28:24 =
`11110` (`11111` with bit 23 = 0 for the shifts):

```
scalar shift by immediate:   01 U 111110 immh immb opcode 1 Rn Rd   (immh != 0000)
scalar three same:           01 U 11110 size 1 Rm opcode(5) 1 Rn Rd
scalar three different:      01 U 11110 size 1 Rm opcode(4) 00 Rn Rd
scalar two-register misc:    01 U 11110 size 10000 opcode 10 Rn Rd
scalar pairwise:             01 U 11110 size 11000 opcode 10 Rn Rd
scalar copy:                 01 op 11110000 imm5 0 imm4 1 Rn Rd
```

A scalar instruction computes one element of `esize` bits (8, 16, 32 or 64) from element 0 of its
sources and writes it to `V[d]`, zeroing bits `[127:esize]` (`V[d] = result` with
`datasize = esize`).

**Not covered (decode to `none`)**:
- the half-precision forms (FEAT_FP16): the classes "scalar three same FP16" and "scalar
  two-register misc FP16" (bits 21:17 differ, they never match the masks below), the `U = 0` FP
  forms of "scalar pairwise" (`FADDP`/`FMAXP`/... `Hd, Vn.2H`), and `immh = 001x` of the scalar
  fixed-point conversions;
- "scalar three same extra" (`SQRDMLAH`/`SQRDMLSH`, FEAT_RDM) and "scalar x indexed element"
  (another group);
- the two scalar words v1 already decodes: `ADDP Dd, Vn.2D` (scalar pairwise, `U = 0`,
  `size = 11`, opcode `11011`) and `DUP <V>d, Vn.T[i]` (the only allocated word of "scalar
  copy"; v1 already rejects its reserved `imm5 = x0000`). So "scalar copy" adds nothing here.

Every other word of the classes is decoded exactly when the Arm ARM allocates it, with the ASL's
`UNDEFINED` size/immh conditions folded into the decoder (`shiftImmValid`, `threeSameValid`,
`threeDiffValid`, `twoRegMiscValid`, `pairwiseValid`).

**Conventions** are v1's: `FPCR = 0` (round to nearest even, no flush to zero, `DN = 0`, `AH = 0`),
untrapped `FPSR` cumulative flags (IEEE flags from v1's `Float` module, `QC` for saturation).
Where v1 has a vector evaluator with exactly the per-lane ASL semantics
(`evalSimdThreeSameExt`, `evalSimdTwoRegMiscExt`, `evalSimdImmShiftNonZeroExt` and their
`…SatFlags`), the scalar form runs it with element 0 of every source and the other lanes zero
(which never saturate, so the `QC` flag is element 0's), and keeps element 0 of the result.
-/

@[expose] public section

namespace Arm64.V2

namespace SimdScalar

/-- A decoded scalar AdvSIMD instruction, as the raw fields of its encoding class. -/
inductive Instr where
  /-- Scalar shift by immediate (`SSHR`, `USHR`, `SSRA`, `USRA`, `SRSHR`, `URSHR`, `SRSRA`, `URSRA`,
  `SRI`, `SHL`, `SLI`, `SQSHL`, `UQSHL`, `SQSHLU`, `SQSHRN`, `SQRSHRN`, `UQSHRN`, `UQRSHRN`,
  `SQSHRUN`, `SQRSHRUN`, `SCVTF`, `UCVTF`, `FCVTZS`, `FCVTZU` (fixed-point)). -/
  | shiftImm (u : Bool) (immh : BitVec 4) (immb : BitVec 3) (opcode : BitVec 5) (rn rd : BitVec 5)
  /-- Scalar three same (`SQADD`, `UQADD`, `SQSUB`, `UQSUB`, `CMGT`, `CMHI`, `CMGE`, `CMHS`,
  `SSHL`, `USHL`, `SQSHL`, `UQSHL`, `SRSHL`, `URSHL`, `SQRSHL`, `UQRSHL`, `ADD`, `SUB`, `CMTST`,
  `CMEQ`, `SQDMULH`, `SQRDMULH`, `FMULX`, `FCMEQ`, `FRECPS`, `FRSQRTS`, `FCMGE`, `FACGE`, `FABD`,
  `FCMGT`, `FACGT`). -/
  | threeSame (u : Bool) (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 5) (rn rd : BitVec 5)
  /-- Scalar three different (`SQDMLAL`, `SQDMLSL`, `SQDMULL`; `U = 0`). -/
  | threeDiff (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 4) (rn rd : BitVec 5)
  /-- Scalar two-register miscellaneous (`SUQADD`, `USQADD`, `SQABS`, `SQNEG`, `CMGT`/`CMGE`/`CMEQ`/
  `CMLE`/`CMLT #0`, `ABS`, `NEG`, `SQXTN`, `UQXTN`, `SQXTUN`, `FCVTXN`, `FCVT{N,M,A,P,Z}{S,U}`,
  `SCVTF`, `UCVTF`, `FCMGT`/`FCMGE`/`FCMEQ`/`FCMLE`/`FCMLT #0.0`, `FRECPE`, `FRSQRTE`, `FRECPX`). -/
  | twoRegMisc (u : Bool) (size : BitVec 2) (opcode : BitVec 5) (rn rd : BitVec 5)
  /-- Scalar pairwise, single and double precision (`U = 1`: `FMAXNMP`, `FADDP`, `FMAXP`,
  `FMINNMP`, `FMINP`). -/
  | pairwise (size : BitVec 2) (opcode : BitVec 5) (rn rd : BitVec 5)
  deriving DecidableEq, Repr

/-! ## Allocation (the ASL decode's `UNDEFINED` conditions) -/

/-- Scalar shift by immediate: allocated `(U, immh, opcode)` (Arm ARM "Advanced SIMD scalar shift by
immediate"; `immh = 0000` is unallocated). -/
def shiftImmValid (u : Bool) (immh : BitVec 4) (opcode : BitVec 5) : Bool :=
  let d64 := immh.getLsbD 3
  immh != 0#4 &&
  match u, opcode.toNat with
  -- SSHR/USHR, SSRA/USRA, SRSHR/URSHR, SRSRA/URSRA: `if immh<3> != '1' then UNDEFINED`.
  | _, 0b00000 | _, 0b00010 | _, 0b00100 | _, 0b00110 => d64
  -- SRI: `immh<3> = 1`.
  | true, 0b01000 => d64
  -- SHL (U = 0), SLI (U = 1): `immh<3> = 1`.
  | _, 0b01010 => d64
  -- SQSHLU: every non-zero immh.
  | true, 0b01100 => true
  -- SQSHL/UQSHL (immediate): every non-zero immh.
  | _, 0b01110 => true
  -- SQSHRUN, SQRSHRUN: `if immh<3> == '1' then UNDEFINED`.
  | true, 0b10000 | true, 0b10001 => !d64
  -- SQSHRN/UQSHRN, SQRSHRN/UQRSHRN: `immh<3> = 0`.
  | _, 0b10010 | _, 0b10011 => !d64
  -- SCVTF/UCVTF, FCVTZS/FCVTZU (fixed-point): `immh = 000x` UNDEFINED; `001x` is half precision
  -- (FEAT_FP16, not covered here).
  | _, 0b11100 | _, 0b11111 => immh.getLsbD 3 || immh.getLsbD 2
  | _, _ => false

/-- Scalar three same: allocated `(U, size, opcode)`. -/
def threeSameValid (u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  let d := size == 3#2
  let sz0x := !size.getLsbD 1
  match u, opcode.toNat with
  -- SQADD/UQADD, SQSUB/UQSUB, SQSHL/UQSHL, SQRSHL/UQRSHL: every size.
  | _, 0b00001 | _, 0b00101 | _, 0b01001 | _, 0b01011 => true
  -- CMGT/CMHI, CMGE/CMHS, SSHL/USHL, SRSHL/URSHL, ADD/SUB, CMTST/CMEQ: `if size != '11' then UNDEFINED`.
  | _, 0b00110 | _, 0b00111 | _, 0b01000 | _, 0b01010 | _, 0b10000 | _, 0b10001 => d
  -- SQDMULH/SQRDMULH: `if size == '11' || size == '00' then UNDEFINED`.
  | _, 0b10110 => size == 1#2 || size == 2#2
  -- FMULX, FCMEQ (register): size = 0x.
  | false, 0b11011 | false, 0b11100 => sz0x
  -- FRECPS (0x), FRSQRTS (1x).
  | false, 0b11111 => true
  -- FCMGE (0x) / FCMGT (1x), FACGE (0x) / FACGT (1x).
  | true, 0b11100 | true, 0b11101 => true
  -- FABD: size = 1x.
  | true, 0b11010 => !sz0x
  | _, _ => false

/-- Scalar three different: `U = 0`, `size ∈ {01, 10}`, `SQDMLAL` (1001), `SQDMLSL` (1011),
`SQDMULL` (1101). -/
def threeDiffValid (u : Bool) (size : BitVec 2) (opcode : BitVec 4) : Bool :=
  !u && (size == 1#2 || size == 2#2) && (opcode == 9#4 || opcode == 11#4 || opcode == 13#4)

/-- Scalar two-register miscellaneous: allocated `(U, size, opcode)`. -/
def twoRegMiscValid (u : Bool) (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  let d := size == 3#2
  let sz0x := !size.getLsbD 1
  match u, opcode.toNat with
  -- SUQADD/USQADD, SQABS/SQNEG: every size.
  | _, 0b00011 | _, 0b00111 => true
  -- CMGT/CMGE #0, CMEQ/CMLE #0, ABS/NEG: `if size != '11' then UNDEFINED`.
  | _, 0b01000 | _, 0b01001 | _, 0b01011 => d
  -- CMLT #0 (U = 0 only).
  | false, 0b01010 => d
  -- SQXTUN (U = 1), SQXTN/UQXTN: `if size == '11' then UNDEFINED`.
  | true, 0b10010 | _, 0b10100 => !d
  -- FCVTXN (U = 1): `if sz == '0' then UNDEFINED`, size = 0x.
  | true, 0b10110 => size == 1#2
  -- FCVTNS/NU (0x) / FCVTPS/PU (1x), FCVTMS/MU (0x) / FCVTZS/ZU (1x).
  | _, 0b11010 | _, 0b11011 => true
  -- FCVTAS/AU: size = 0x.
  | _, 0b11100 => sz0x
  -- SCVTF/UCVTF (0x), FRECPE/FRSQRTE (1x).
  | _, 0b11101 => true
  -- FCMGT/FCMGE #0.0, FCMEQ/FCMLE #0.0: size = 1x.
  | _, 0b01100 | _, 0b01101 => !sz0x
  -- FCMLT #0.0, FRECPX (U = 0): size = 1x.
  | false, 0b01110 | false, 0b11111 => !sz0x
  | _, _ => false

/-- Scalar pairwise with `U = 1` (single/double precision): `FMAXNMP`/`FMINNMP` (01100),
`FADDP` (01101, size = 0x), `FMAXP`/`FMINP` (01111). -/
def pairwiseValid (size : BitVec 2) (opcode : BitVec 5) : Bool :=
  opcode == 0b01100#5 || opcode == 0b01111#5 || (opcode == 0b01101#5 && !size.getLsbD 1)

/-! ## Decoder -/

/-- Decode a word of the scalar AdvSIMD classes (see the module docstring). -/
def decode (w : BitVec 32) : Option Instr :=
  let u := w.getLsbD 29
  let size : BitVec 2 := w.extractLsb' 22 2
  let rm : BitVec 5 := w.extractLsb' 16 5
  let rn : BitVec 5 := w.extractLsb' 5 5
  let rd : BitVec 5 := w.extractLsb' 0 5
  -- Scalar shift by immediate: `01 U 111110 immh immb opcode 1 Rn Rd`.
  if (w &&& 0xdf800400#32) == 0x5f000400#32 then
    let immh : BitVec 4 := w.extractLsb' 19 4
    let opcode : BitVec 5 := w.extractLsb' 11 5
    if shiftImmValid u immh opcode then
      some (.shiftImm u immh (w.extractLsb' 16 3) opcode rn rd)
    else none
  -- Scalar three same: `01 U 11110 size 1 Rm opcode 1 Rn Rd`.
  else if (w &&& 0xdf200400#32) == 0x5e200400#32 then
    let opcode : BitVec 5 := w.extractLsb' 11 5
    if threeSameValid u size opcode then some (.threeSame u size rm opcode rn rd) else none
  -- Scalar three different: `01 U 11110 size 1 Rm opcode 00 Rn Rd`.
  else if (w &&& 0xdf200c00#32) == 0x5e200000#32 then
    let opcode : BitVec 4 := w.extractLsb' 12 4
    if threeDiffValid u size opcode then some (.threeDiff size rm opcode rn rd) else none
  -- Scalar two-register miscellaneous: `01 U 11110 size 10000 opcode 10 Rn Rd`.
  else if (w &&& 0xdf3e0c00#32) == 0x5e200800#32 then
    let opcode : BitVec 5 := w.extractLsb' 12 5
    if twoRegMiscValid u size opcode then some (.twoRegMisc u size opcode rn rd) else none
  -- Scalar pairwise: `01 U 11110 size 11000 opcode 10 Rn Rd`. `U = 0` is `ADDP` (v1) or FP16.
  else if (w &&& 0xdf3e0c00#32) == 0x5e300800#32 then
    let opcode : BitVec 5 := w.extractLsb' 12 5
    if u && pairwiseValid size opcode then some (.pairwise size opcode rn rd) else none
  else none

/-! ## Helpers -/

/-- The low `n` bits of a 128-bit value (element 0 of size `n`, the rest zeroed). -/
def lowBits (n : Nat) (v : BitVec 128) : BitVec 128 :=
  v &&& ((1#128 <<< n) - 1#128)

/-- `Ones(n)` zero-extended to 128 bits. -/
def onesN (n : Nat) : BitVec 128 :=
  (1#128 <<< n) - 1#128

/-- Write the scalar result `res` (already zero above `esize`) to `V[d]`, accumulate `flags` into
`FPSR`, and advance `PC`. -/
def finish (s : State) (rd : BitVec 5) (res : BitVec 128) (flags : BitVec 32) : State :=
  ((s.writeVReg128 rd res).orFpsr flags).advancePC

/-- Fail closed on a combination the decoder never produces (kept for totality). -/
def undefinedFields (s : State) (what : String) : State :=
  { s with status := .Exception (toString "AdvSIMD scalar: unallocated field combination in " ++ what) }

/-- Finish with element 0 (`esize` bits) of a v1 vector evaluator's result, with its `QC` flag. -/
def finishExcept (s : State) (rd : BitVec 5) (esize : Nat) (r : Except String (BitVec 128))
    (flags : Option (BitVec 32)) : State :=
  match r with
  | .ok v => finish s rd (lowBits esize v) (flags.getD 0#32)
  | .error msg => { s with status := .Exception msg }

/-- The FP format of a scalar FP instruction from its `sz` bit (`0`: single, `1`: double). -/
def fpFmt (sz : Bool) : FpFormat := if sz then fpFormat64 else fpFormat32

/-- Element 0 of a register as a value of format `fmt`. -/
def toFp (fmt : FpFormat) (v : BitVec 128) : BitVec fmt.width :=
  BitVec.ofNat fmt.width v.toNat

/-- A value of format `fmt`, zero-extended to 128 bits. -/
def ofFp {fmt : FpFormat} (x : BitVec fmt.width) : BitVec 128 :=
  BitVec.ofNat 128 x.toNat

/-- `FPTwo`, `FPOnePointFive` and other small constants: `sig * 2^exp2` with `sig` odd and below
`2^fracBits` (positive, normal). -/
def fpConst (fmt : FpFormat) (biasedExp frac : Nat) : BitVec fmt.width :=
  BitVec.ofNat fmt.width (fmt.packNat false biasedExp frac)

/-! ## Floating-point helpers (ASL shared pseudocode, `FPCR = 0`) -/

/-- ASL `FPCompareEQ`: false on a NaN operand; `InvalidOp` only for a signalling NaN. -/
def fpCompareEQ (fmt : FpFormat) (a b : BitVec fmt.width) : Bool × BitVec 32 :=
  if fpIsNaN fmt a || fpIsNaN fmt b then
    (false, if fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b then fpsrIOC else 0#32)
  else (fpEq fmt a b, 0#32)

/-- ASL `FPCompareGE`: false and `InvalidOp` on any NaN operand. -/
def fpCompareGE (fmt : FpFormat) (a b : BitVec fmt.width) : Bool × BitVec 32 :=
  if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
  else (fpEq fmt a b || fpLt fmt b a, 0#32)

/-- ASL `FPCompareGT`: false and `InvalidOp` on any NaN operand. -/
def fpCompareGT (fmt : FpFormat) (a b : BitVec fmt.width) : Bool × BitVec 32 :=
  if fpIsNaN fmt a || fpIsNaN fmt b then (false, fpsrIOC)
  else (fpLt fmt b a, 0#32)

/-- ASL `FPProcessNaN` (`DN = 0`): a signalling NaN is quietened and raises `InvalidOp`. -/
def fpProcessNaN (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  if fpIsSignalingNaN fmt x then
    (x ||| BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1)), fpsrIOC)
  else (x, 0#32)

/-- ASL `FPMulX` (`FMULX`): `FPMul`, except that `±Inf × ±0` gives `±2.0` (sign `sign1 EOR sign2`)
instead of the default NaN. -/
def fpMulX (fmt : FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some r => r
  | none =>
    if (fpIsInf fmt a && fpIsZero fmt b) || (fpIsZero fmt a && fpIsInf fmt b) then
      let two := fpConst fmt (fmt.bias + 1).toNat 0
      (if a.msb != b.msb then fpNeg fmt two else two, 0#32)
    else fpMul fmt .RNE a b

/-- ASL `FPRecipStepFused` (`FRECPS`, `isRsqrt = false`: `2.0 - a*b`) and `FPRSqrtStepFused`
(`FRSQRTS`, `isRsqrt = true`: `(3.0 - a*b) / 2.0`), each with one rounding. The ASL negates `op1`
first (so a NaN `op1` comes back with its sign flipped), processes NaNs, returns `2.0` / `1.5` for
`Inf × 0`, `±Inf` (sign `sign1 EOR sign2` of the negated `op1`) for an infinite operand, and
otherwise rounds the exact value (exact zero is `+0.0` under round to nearest). -/
def fpStepFused (fmt : FpFormat) (isRsqrt : Bool) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  let na := fpNeg fmt a
  match processNaNs2 fmt na b with
  | some r => r
  | none =>
    let constant : BitVec fmt.width :=
      if isRsqrt then fpConst fmt fmt.bias.toNat (1 <<< (fmt.fracBits - 1))
      else fpConst fmt (fmt.bias + 1).toNat 0
    let signP := na.msb != b.msb
    if (fpIsInf fmt na && fpIsZero fmt b) || (fpIsZero fmt na && fpIsInf fmt b) then
      (constant, 0#32)
    else if fpIsInf fmt na || fpIsInf fmt b then
      (BitVec.ofNat fmt.width (fmt.packInf signP), 0#32)
    else if fpIsZero fmt na || fpIsZero fmt b then
      -- `2.0 + 0` / `(3.0 + 0) / 2` are exact.
      (constant, 0#32)
    else
      let (_, sig1, e1) := fmt.unpackFinite na.toNat
      let (_, sig2, e2) := fmt.unpackFinite b.toNat
      -- `2.0 = 1 * 2^1`; `3.0 / 2 = 3 * 2^-1`, and the product is halved by `exp2 - 1`.
      let (raw, flags) :=
        if isRsqrt then addFiniteDyadic fmt .RNE false 3 (-1) signP (sig1 * sig2) (e1 + e2 - 1)
        else addFiniteDyadic fmt .RNE false 1 1 signP (sig1 * sig2) (e1 + e2)
      (BitVec.ofNat fmt.width raw, flags)

/-- ASL `RecipEstimate(a, FALSE)` for `256 ≤ a < 512`. -/
def recipEstimate (a : Nat) : Nat :=
  let a := a * 2 + 1
  let b := (1 <<< 19) / a
  (b + 1) / 2

/-- ASL `RecipSqrtEstimate(a, FALSE)` for `128 ≤ a < 512`: the smallest `b ≥ 512` with
`a * (b+1)^2 ≥ 2^28` (the ASL `while` loop; it ends below `b = 1024`). -/
def recipSqrtEstimate (a : Nat) : Nat :=
  let a := if a < 256 then a * 2 + 1 else (((a >>> 1) <<< 1) + 1) * 2
  let b := (List.range 512).foldr (fun k acc =>
    let cand := 512 + k
    if a * (cand + 1) * (cand + 1) < (1 <<< 28) then acc else min acc cand) 1024
  (b + 1) / 2

/-- ASL `FPRecipEstimate` (`FRECPE`) for single/double precision, `FPCR = 0`. The 52-bit `fraction`
of the ASL is the operand's fraction shifted to the top of 52 bits. -/
def fpRecipEstimate (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let (sign, exp, frac) := fmt.unpackRaw x.toNat
  match fmt.unpackFp x with
  | .nan _ => fpProcessNaN fmt x
  | .inf _ => (BitVec.ofNat fmt.width (fmt.packZero sign), 0#32)
  | .zero _ => (BitVec.ofNat fmt.width (fmt.packInf sign), fpsrDZC)
  | .finite .. =>
    -- `Abs(value) < 2.0^-(bias+1)`: subnormals with the top two fraction bits clear. Round to
    -- nearest: `overflow_to_inf`, `Overflow` and `Inexact`.
    if exp == 0 && frac < (1 <<< (fmt.fracBits - 2)) then
      (BitVec.ofNat fmt.width (fmt.packInf sign), fpsrOFC ||| fpsrIXC)
    else
      let fraction : Nat := frac <<< (52 - fmt.fracBits)
      let (e, f) : Int × Nat :=
        if exp == 0 then
          if (fraction >>> 51) % 2 == 0 then (-1, (fraction <<< 2) % (1 <<< 52))
          else (0, (fraction <<< 1) % (1 <<< 52))
        else (Int.ofNat exp, fraction)
      let scaled := 256 + (f >>> 44)
      let estimate := recipEstimate scaled
      -- `result_exp = 253 - exp` (single), `2045 - exp` (double): `2 * bias - 1 - exp`.
      let resultExp : Int := 2 * fmt.bias - 1 - e
      let fr : Nat := (estimate % 256) <<< 44
      let (re, fr) : Nat × Nat :=
        if resultExp == 0 then (0, (1 <<< 51) ||| (fr >>> 1))
        else if resultExp == -1 then (0, (1 <<< 50) ||| (fr >>> 2))
        else (resultExp.toNat, fr)
      (BitVec.ofNat fmt.width (fmt.packNat sign re (fr >>> (52 - fmt.fracBits))), 0#32)

/-- ASL `FPRSqrtEstimate` (`FRSQRTE`) for single/double precision, `FPCR = 0`. -/
def fpRSqrtEstimate (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let (sign, exp, frac) := fmt.unpackRaw x.toNat
  match fmt.unpackFp x with
  | .nan _ => fpProcessNaN fmt x
  | .zero _ => (BitVec.ofNat fmt.width (fmt.packInf sign), fpsrDZC)
  | _ =>
    if sign then (BitVec.ofNat fmt.width fmt.defaultNaN, fpsrIOC)
    else if exp == fmt.maxExp then (BitVec.ofNat fmt.width (fmt.packZero false), 0#32)
    else
      let fraction : Nat := frac <<< (52 - fmt.fracBits)
      -- Subnormal: shift left until `fraction<51> = 1` (one decrement of `exp` per shift), then
      -- drop that leading one.
      let (e, f) : Int × Nat :=
        if exp == 0 then
          let lz := 51 - Nat.log2 fraction
          (-Int.ofNat lz, (fraction <<< (lz + 1)) % (1 <<< 52))
        else (Int.ofNat exp, fraction)
      let scaled := if e % 2 == 0 then 256 + (f >>> 44) else 128 + (f >>> 45)
      -- `result_exp = (380 - exp) DIV 2` (single), `(3068 - exp) DIV 2` (double).
      let resultExp : Int := (3 * fmt.bias - 1 - e) / 2
      let estimate := recipSqrtEstimate scaled
      (BitVec.ofNat fmt.width
        (fmt.packNat false resultExp.toNat (((estimate % 256) <<< 44) >>> (52 - fmt.fracBits))),
       0#32)

/-- ASL `FPRecpX` (`FRECPX`): NaNs processed; otherwise `sign : NOT(exp) : Zeros`, with
`exp = 0` (zero, subnormal) giving the maximum normal exponent. -/
def fpRecpX (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let (sign, exp, _) := fmt.unpackRaw x.toNat
  if fpIsNaN fmt x then fpProcessNaN fmt x
  else if exp == 0 then (BitVec.ofNat fmt.width (fmt.packNat sign (fmt.maxExp - 1) 0), 0#32)
  else (BitVec.ofNat fmt.width (fmt.packNat sign (fmt.maxExp - exp) 0), 0#32)

/-- `FCVTXN`: ASL `FPConvert(element, fpcr, FPRounding_ODD, 32)` from double. Round to odd is
round toward zero, then the result's least significant bit is set when the rounding was inexact
(overflow gives the largest normal number, already odd). -/
def fpCvtRoundOdd (x : BitVec 64) : BitVec 32 × BitVec 32 :=
  let (r, flags) := fpConvert fpFormat64 fpFormat32 .RTZ x
  let r32 : BitVec 32 := BitVec.ofNat 32 r.toNat
  (if (flags &&& fpsrIXC) != 0#32 then r32 ||| 1#32 else r32, flags)

/-! ## Execution -/

/-- Scalar shift by immediate. -/
def execShiftImm (u : Bool) (immh : BitVec 4) (immb : BitVec 3) (opcode : BitVec 5)
    (rn rd : BitVec 5) (s : State) : State :=
  let immhb := (immh ++ immb).toNat
  -- `esize = 8 << HighestSetBit(immh)`.
  let esize := if immh.getLsbD 3 then 64 else if immh.getLsbD 2 then 32
    else if immh.getLsbD 1 then 16 else 8
  let vn := s.readVReg128 rn
  let vd := s.readVReg128 rd
  match u, opcode.toNat with
  -- SSHR/USHR/SSRA/USRA/SRSHR/URSHR/SRSRA/URSRA (64-bit): v1's vector evaluator on lane 0.
  | _, 0b00000 | _, 0b00010 | _, 0b00100 | _, 0b00110 =>
    finishExcept s rd 64
      (evalSimdImmShiftNonZeroExt true u immh immb opcode (lowBits 64 vd) (lowBits 64 vn)) none
  -- SHL: `shift = UInt(immh:immb) - 64`; `LSL(element, shift)`.
  | false, 0b01010 => finish s rd (lowBits 64 (lowBits 64 vn <<< (immhb - 64))) 0#32
  -- SRI: `shift = 128 - UInt(immh:immb)` in 1..64; `mask = LSR(Ones(64), shift)`;
  -- `result = (element2 AND NOT mask) OR LSR(element1, shift)`.
  | true, 0b01000 =>
    let sh := 128 - immhb
    let mask := onesN 64 >>> sh
    finish s rd (lowBits 64 ((vd &&& ~~~mask) ||| (lowBits 64 vn >>> sh))) 0#32
  -- SLI: `shift = UInt(immh:immb) - 64` in 0..63; `mask = LSL(Ones(64), shift)`.
  | true, 0b01010 =>
    let sh := immhb - 64
    let mask := lowBits 64 (onesN 64 <<< sh)
    finish s rd (lowBits 64 ((vd &&& ~~~mask) ||| (lowBits 64 (vn <<< sh) &&& mask))) 0#32
  -- SQSHLU, SQSHL/UQSHL (immediate), every element size: v1's evaluator on lane 0.
  | true, 0b01100 | _, 0b01110 =>
    let n := lowBits esize vn
    finishExcept s rd esize
      (evalSimdImmShiftNonZeroExt true u immh immb opcode (lowBits esize vd) n)
      (evalSimdImmShiftNonZeroExtSatFlags true u immh immb opcode n)
  -- SQSHRUN/SQRSHRUN, SQSHRN/SQRSHRN, UQSHRN/UQRSHRN: `esize`-bit result from the `2*esize`-bit
  -- element 0; v1's narrowing evaluator with `Q = 0` on lane 0.
  | true, 0b10000 | true, 0b10001 | _, 0b10010 | _, 0b10011 =>
    let n := lowBits (2 * esize) vn
    finishExcept s rd esize
      (evalSimdImmShiftNonZeroExt false u immh immb opcode 0#128 n)
      (evalSimdImmShiftNonZeroExtSatFlags false u immh immb opcode n)
  -- SCVTF/UCVTF (fixed-point): `fracbits = (esize * 2) - UInt(immh:immb)`;
  -- `FixedToFP(element, fracbits, unsigned, fpcr, FPRoundingMode(fpcr), esize)`.
  | _, 0b11100 =>
    if esize < 32 then undefinedFields s "scalar shift by immediate (FP16)" else
    let fmt := fpFmt (esize == 64)
    let (r, flags) := fixedToFp fmt u .RNE (2 * esize - immhb) (BitVec.ofNat esize vn.toNat)
    finish s rd (ofFp r) flags
  -- FCVTZS/FCVTZU (fixed-point): `FPToFixed(element, fracbits, unsigned, fpcr, FPRounding_ZERO, esize)`.
  | _, 0b11111 =>
    if esize < 32 then undefinedFields s "scalar shift by immediate (FP16)" else
    let fmt := fpFmt (esize == 64)
    let (r, flags) := fpToInt fmt esize u .RTZ (2 * esize - immhb) (toFp fmt vn)
    finish s rd (BitVec.ofNat 128 r.toNat) flags
  | _, _ => undefinedFields s "scalar shift by immediate"

/-- Scalar three same. -/
def execThreeSame (u : Bool) (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 5)
    (rn rd : BitVec 5) (s : State) : State :=
  let esize := 8 <<< size.toNat
  let vnFull := s.readVReg128 rn
  let vmFull := s.readVReg128 rm
  -- Integer forms: element 0 of `esize` bits (`esize = 64` except for the saturating forms).
  let vn := lowBits esize vnFull
  let vm := lowBits esize vmFull
  let vd := lowBits esize (s.readVReg128 rd)
  let a := simdLaneSInt 64 vn
  let b := simdLaneSInt 64 vm
  let ua := simdLaneUInt 64 vn
  let ub := simdLaneUInt 64 vm
  let mask (c : Bool) : BitVec 128 := if c then onesN 64 else 0#128
  -- FP forms: `esize = 32 << UInt(sz)`, `sz = size<0>`.
  let sz := size.getLsbD 0
  let fesize := if sz then 64 else 32
  let fmt := fpFmt sz
  let fa := toFp fmt vnFull
  let fb := toFp fmt vmFull
  let fpCmpResult (r : Bool × BitVec 32) : State :=
    finish s rd (if r.1 then onesN fesize else 0#128) r.2
  let fpResult (r : BitVec fmt.width × BitVec 32) : State := finish s rd (ofFp r.1) r.2
  match u, opcode.toNat with
  -- SQADD/UQADD, SQSUB/UQSUB, SQSHL/UQSHL, SRSHL/URSHL, SQRSHL/UQRSHL, SQDMULH/SQRDMULH:
  -- v1's vector evaluator on lane 0.
  | _, 0b00001 | _, 0b00101 | _, 0b01001 | _, 0b01010 | _, 0b01011 | _, 0b10110 =>
    finishExcept s rd esize (evalSimdThreeSameExt true u size opcode vd vn vm)
      (evalSimdThreeSameExtSatFlags true u size opcode vn vm)
  -- CMGT (`SInt >`) / CMHI (`UInt >`).
  | false, 0b00110 => finish s rd (mask (a > b)) 0#32
  | true, 0b00110 => finish s rd (mask (ua > ub)) 0#32
  -- CMGE (`SInt >=`) / CMHS (`UInt >=`).
  | false, 0b00111 => finish s rd (mask (a >= b)) 0#32
  | true, 0b00111 => finish s rd (mask (ua >= ub)) 0#32
  -- SSHL/USHL: `shift = SInt(element2<7:0>)`; `element = Int(element1, unsigned) << shift`
  -- (a negative shift is an arithmetic right shift, rounding toward -Inf); low 64 bits.
  | _, 0b01000 =>
    let shift : Int := (vm.truncate 8).toInt
    let val : Int := if u then ua else a
    let r : Int :=
      if shift ≥ 0 then val * Int.ofNat (1 <<< shift.toNat) else aslRShr val (-shift).toNat false
    finish s rd (intToSimdLane 64 r) 0#32
  -- ADD / SUB (64-bit, modulo 2^64).
  | false, 0b10000 => finish s rd (lowBits 64 (vn + vm)) 0#32
  | true, 0b10000 => finish s rd (lowBits 64 (vn - vm)) 0#32
  -- CMTST (`(element1 AND element2) != 0`) / CMEQ (`element1 == element2`).
  | false, 0b10001 => finish s rd (mask ((vn &&& vm) != 0#128)) 0#32
  | true, 0b10001 => finish s rd (mask (vn == vm)) 0#32
  -- FMULX.
  | false, 0b11011 => fpResult (fpMulX fmt fa fb)
  -- FCMEQ (register).
  | false, 0b11100 => fpCmpResult (fpCompareEQ fmt fa fb)
  -- FRECPS (size = 0x) / FRSQRTS (size = 1x).
  | false, 0b11111 => fpResult (fpStepFused fmt (size.getLsbD 1) fa fb)
  -- FCMGE (0x) / FCMGT (1x) (register).
  | true, 0b11100 =>
    fpCmpResult (if size.getLsbD 1 then fpCompareGT fmt fa fb else fpCompareGE fmt fa fb)
  -- FACGE (0x) / FACGT (1x): compare `FPAbs` of both operands.
  | true, 0b11101 =>
    let xa := fpAbs fmt fa
    let xb := fpAbs fmt fb
    fpCmpResult (if size.getLsbD 1 then fpCompareGT fmt xa xb else fpCompareGE fmt xa xb)
  -- FABD: `FPAbs(FPSub(element1, element2))` (FPAbs clears the sign of a NaN too, `AH = 0`).
  | true, 0b11010 =>
    let (d, flags) := fpSub fmt .RNE fa fb
    fpResult (fpAbs fmt d, flags)
  | _, _ => undefinedFields s "scalar three same"

/-- Scalar three different: `SQDMULL`, `SQDMLAL`, `SQDMLSL` (`esize` = 16 or 32, `2*esize`-bit
result). ASL: `product = SignedSatQ(2 * SInt(element1) * SInt(element2), 2*esize)`;
`accum = SInt(Elem[operand3]) ± SInt(product)`; `SignedSatQ(accum, 2*esize)`; `QC` if either
saturated. -/
def execThreeDiff (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 4) (rn rd : BitVec 5)
    (s : State) : State :=
  let esize := 8 <<< size.toNat
  let w := 2 * esize
  let a := simdLaneSInt esize (s.readVReg128 rn)
  let b := simdLaneSInt esize (s.readVReg128 rm)
  let prod := 2 * a * b
  let p := aslSignedSat w prod
  let sat1 := aslSignedSatFlag w prod
  let qc (sat : Bool) : BitVec 32 := if sat then fpsrQC else 0#32
  if opcode == 13#4 then
    finish s rd p (qc sat1)
  else
    let acc := simdLaneSInt w (s.readVReg128 rd)
    let pv := simdLaneSInt w p
    let r := if opcode == 11#4 then acc - pv else acc + pv
    finish s rd (aslSignedSat w r) (qc (sat1 || aslSignedSatFlag w r))

/-- Scalar two-register miscellaneous. -/
def execTwoRegMisc (u : Bool) (size : BitVec 2) (opcode : BitVec 5) (rn rd : BitVec 5)
    (s : State) : State :=
  let esize := 8 <<< size.toNat
  let vnFull := s.readVReg128 rn
  let vn := lowBits esize vnFull
  let vd := lowBits esize (s.readVReg128 rd)
  let a := simdLaneSInt 64 vn
  let mask (c : Bool) : BitVec 128 := if c then onesN 64 else 0#128
  let sz := size.getLsbD 0
  let fesize := if sz then 64 else 32
  let fmt := fpFmt sz
  let fx := toFp fmt vnFull
  let fzero : BitVec fmt.width := 0#(fmt.width)
  let fpCmpResult (r : Bool × BitVec 32) : State :=
    finish s rd (if r.1 then onesN fesize else 0#128) r.2
  let fpResult (r : BitVec fmt.width × BitVec 32) : State := finish s rd (ofFp r.1) r.2
  -- `FPToFixed(element, 0, unsigned, fpcr, rounding, esize)`.
  let fcvt (rmode : FpRoundMode) : State :=
    let (r, flags) := fpToInt fmt fesize u rmode 0 fx
    finish s rd (BitVec.ofNat 128 r.toNat) flags
  match u, opcode.toNat with
  -- SUQADD/USQADD, SQABS/SQNEG, ABS/NEG: v1's vector evaluator on lane 0.
  | _, 0b00011 | _, 0b00111 | _, 0b01011 =>
    finishExcept s rd esize (evalSimdTwoRegMiscExt true u size opcode vd vn)
      (evalSimdTwoRegMiscExtSatFlags true u size opcode vd vn)
  -- SQXTUN, SQXTN/UQXTN: `esize`-bit result from the `2*esize`-bit element 0 (v1, `Q = 0`).
  | true, 0b10010 | _, 0b10100 =>
    let n := lowBits (2 * esize) vnFull
    finishExcept s rd esize (evalSimdTwoRegMiscExt false u size opcode 0#128 n)
      (evalSimdTwoRegMiscExtSatFlags false u size opcode 0#128 n)
  -- CMGT #0 / CMGE #0 (signed), CMEQ #0 / CMLE #0, CMLT #0 (64-bit).
  | false, 0b01000 => finish s rd (mask (a > 0)) 0#32
  | true, 0b01000 => finish s rd (mask (a >= 0)) 0#32
  | false, 0b01001 => finish s rd (mask (a == 0)) 0#32
  | true, 0b01001 => finish s rd (mask (a <= 0)) 0#32
  | false, 0b01010 => finish s rd (mask (a < 0)) 0#32
  -- FCVTXN Sd, Dn (round to odd).
  | true, 0b10110 =>
    let (r, flags) := fpCvtRoundOdd (vnFull.truncate 64)
    finish s rd (r.zeroExtend 128) flags
  -- FCVTNS/NU (0x, to nearest even), FCVTPS/PU (1x, toward +Inf).
  | _, 0b11010 => fcvt (if size.getLsbD 1 then .RTP else .RNE)
  -- FCVTMS/MU (0x, toward -Inf), FCVTZS/ZU (1x, toward zero).
  | _, 0b11011 => fcvt (if size.getLsbD 1 then .RTZ else .RTN)
  -- FCVTAS/AU (to nearest, ties away).
  | _, 0b11100 => fcvt .RNA
  | _, 0b11101 =>
    if size.getLsbD 1 then
      -- FRECPE (U = 0) / FRSQRTE (U = 1).
      fpResult (if u then fpRSqrtEstimate fmt fx else fpRecipEstimate fmt fx)
    else
      -- SCVTF/UCVTF (integer): `FixedToFP(element, 0, unsigned, fpcr, FPRoundingMode(fpcr), esize)`.
      let (r, flags) := fixedToFp fmt u .RNE 0 (BitVec.ofNat fesize vnFull.toNat)
      fpResult (r, flags)
  -- FCMGT #0.0 (`FPCompareGT(element, 0)`) / FCMGE #0.0 (`FPCompareGE(element, 0)`).
  | false, 0b01100 => fpCmpResult (fpCompareGT fmt fx fzero)
  | true, 0b01100 => fpCmpResult (fpCompareGE fmt fx fzero)
  -- FCMEQ #0.0 (`FPCompareEQ(element, 0)`) / FCMLE #0.0 (`FPCompareGE(0, element)`).
  | false, 0b01101 => fpCmpResult (fpCompareEQ fmt fx fzero)
  | true, 0b01101 => fpCmpResult (fpCompareGE fmt fzero fx)
  -- FCMLT #0.0 (`FPCompareGT(0, element)`).
  | false, 0b01110 => fpCmpResult (fpCompareGT fmt fzero fx)
  -- FRECPX.
  | false, 0b11111 => fpResult (fpRecpX fmt fx)
  | _, _ => undefinedFields s "scalar two-register misc"

/-- Scalar pairwise (`U = 1`): ASL `Reduce(op, V[n]<2*esize-1:0>, esize)` = `op(element0, element1)`. -/
def execPairwise (size : BitVec 2) (opcode : BitVec 5) (rn rd : BitVec 5) (s : State) : State :=
  let sz := size.getLsbD 0
  let fesize := if sz then 64 else 32
  let fmt := fpFmt sz
  let v := s.readVReg128 rn
  let e0 := toFp fmt v
  let e1 := toFp fmt (v >>> fesize)
  let isMin := size.getLsbD 1
  let r : BitVec fmt.width × BitVec 32 :=
    match opcode.toNat with
    -- FMAXNMP / FMINNMP: `FPMaxNum` / `FPMinNum`.
    | 0b01100 => fpMinMax fmt (!isMin) true e0 e1
    -- FADDP: `FPAdd`.
    | 0b01101 => fpAdd fmt .RNE e0 e1
    -- FMAXP / FMINP: `FPMax` / `FPMin`.
    | _ => fpMinMax fmt (!isMin) false e0 e1
  finish s rd (ofFp r.1) r.2

/-- Execute a scalar AdvSIMD instruction (including the `PC` advance). -/
def exec : Instr → State → State
  | .shiftImm u immh immb opcode rn rd =>
    if shiftImmValid u immh opcode then execShiftImm u immh immb opcode rn rd
    else fun s => undefinedFields s "scalar shift by immediate"
  | .threeSame u size rm opcode rn rd =>
    if threeSameValid u size opcode then execThreeSame u size rm opcode rn rd
    else fun s => undefinedFields s "scalar three same"
  | .threeDiff size rm opcode rn rd =>
    if threeDiffValid false size opcode then execThreeDiff size rm opcode rn rd
    else fun s => undefinedFields s "scalar three different"
  | .twoRegMisc u size opcode rn rd =>
    if twoRegMiscValid u size opcode then execTwoRegMisc u size opcode rn rd
    else fun s => undefinedFields s "scalar two-register misc"
  | .pairwise size opcode rn rd =>
    if pairwiseValid size opcode then execPairwise size opcode rn rd
    else fun s => undefinedFields s "scalar pairwise"

end SimdScalar

/-- The AdvSIMD scalar extension. Every instruction needs `HWCAP_FP` and `HWCAP_ASIMD`
(`CheckFPAdvSIMDEnabled64`); none of the covered forms needs a further feature (the FEAT_FP16
and FEAT_RDM forms are not decoded). -/
def simdScalar : Ext where
  Instr := SimdScalar.Instr
  decode := SimdScalar.decode
  reqs _ := fpsimd
  exec := SimdScalar.exec

end Arm64.V2


