-- Prove2me | Definitions.hex_5c.hex_02.Def_Arm64V2_SimdElem
-- name    : Arm64V2_SimdElem
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:15:49.077208+00:00
-- url     : https://prove2.me/theorems/5c025b74-0c40-5c09-a0a5-63f95b761633
-- title:
--   Arm64 semantics v2 — Arm64.V2.simdElem: AdvSIMD vector and scalar x indexed element
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_SimdElem.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_SimdElem.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_SimdElem.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_b5.hex_0f.Def_Arm64V2_Ext
public import Definitions.hex_f3.hex_f8.Def_Arm64V2_BaseReqs

/-!
# `Arm64.V2.simdElem`: AdvSIMD vector and scalar x indexed element

The Arm ARM (DDI 0487) encoding classes "Advanced SIMD vector x indexed element" and
"Advanced SIMD scalar x indexed element":

```
vector:  0 Q U 01111 size L M Rm opcode H 0 Rn Rd
scalar:  0 1 U 11111 size L M Rm opcode H 0 Rn Rd
```

v1's `Arm64.decode` rejects both classes entirely, so there is no overlap with v1.

Covered (Arm ARM instruction pages "... (by element)"):

| U | size  | opcode | vector                    | scalar          | feature        |
|---|-------|--------|---------------------------|-----------------|----------------|
| 0 | 01,10 | 0010   | `SMLAL{2}`                | —               |                |
| 0 | 01,10 | 0011   | `SQDMLAL{2}`              | `SQDMLAL`       |                |
| 0 | 01,10 | 0110   | `SMLSL{2}`                | —               |                |
| 0 | 01,10 | 0111   | `SQDMLSL{2}`              | `SQDMLSL`       |                |
| 0 | 01,10 | 1000   | `MUL`                     | —               |                |
| 0 | 01,10 | 1010   | `SMULL{2}`                | —               |                |
| 0 | 01,10 | 1011   | `SQDMULL{2}`              | `SQDMULL`       |                |
| 0 | 01,10 | 1100   | `SQDMULH`                 | `SQDMULH`       |                |
| 0 | 01,10 | 1101   | `SQRDMULH`                | `SQRDMULH`      |                |
| 0 | 10    | 1110   | `SDOT`                    | —               | FEAT_DotProd   |
| 0 | 00    | 0001/0101/1001 | `FMLA`/`FMLS`/`FMUL` (half) | same      | FEAT_FP16      |
| 0 | 1x    | 0001/0101/1001 | `FMLA`/`FMLS`/`FMUL` (`sz = size<0>`) | same |            |
| 1 | 01,10 | 0000   | `MLA`                     | —               |                |
| 1 | 01,10 | 0010   | `UMLAL{2}`                | —               |                |
| 1 | 01,10 | 0100   | `MLS`                     | —               |                |
| 1 | 01,10 | 0110   | `UMLSL{2}`                | —               |                |
| 1 | 01,10 | 1010   | `UMULL{2}`                | —               |                |
| 1 | 01,10 | 1101   | `SQRDMLAH`                | `SQRDMLAH`      | FEAT_RDM       |
| 1 | 01,10 | 1111   | `SQRDMLSH`                | `SQRDMLSH`      | FEAT_RDM       |
| 1 | 10    | 1110   | `UDOT`                    | —               | FEAT_DotProd   |
| 1 | 00    | 1001   | `FMULX` (half)            | same            | FEAT_FP16      |
| 1 | 1x    | 1001   | `FMULX`                   | same            |                |

Index and `Rm` (the shared decode of each page):

- 16-bit integer and half-precision elements: `index = UInt(H:L:M)`, `Rm` is the 4-bit field
  (`V0`–`V15`);
- 32-bit integer and single-precision elements, `SDOT`/`UDOT`: `index = UInt(H:L)`, `m = UInt(M:Rm)`;
- double precision: `index = UInt(H)`, `m = UInt(M:Rm)`; `L = 1` is UNDEFINED, and so is the vector
  form with `Q = 0` (`sz:Q = 10`).

Integer `size` `00` and `11` are UNDEFINED. Left out (decode `none`): `FMLAL`/`FMLSL{2}`
(FEAT_FHM), `FCMLA` (FEAT_FCMA), `SUDOT`/`USDOT` (FEAT_I8MM), `BFDOT`/`BFMLAL{B,T}` (FEAT_BF16) and
the FEAT_FP8 forms (`FDOT`, `FMLAL{B,T}`, `FMLALL..`); the rest of the two classes is UNALLOCATED.

Conventions are v1's: `FPCR = 0` (round to nearest even, no flush to zero, default NaN off,
`FPCR.AH = 0`), IEEE flags and `QC` accumulate into `FPSR`, and a scalar or 64-bit vector result
zeroes the rest of the destination register (`V[d, datasize] = result`). Element arithmetic reuses
v1 (`getSimdLane`, `simdLaneSInt`/`simdLaneUInt`, `intToSimdLane`, `aslRShr`, `aslSignedSat`,
`fpMul`, `fpFma`, `fpNeg`, `processNaNs2`). Every decoded instruction executes; none ends the run
with `.Exception`.
-/

@[expose] public section

namespace Arm64.V2

namespace SimdElem

/-- Integer by-element operations. -/
inductive IntOp where
  /-- `MUL` (by element), vector only. -/
  | mul
  /-- `MLA` (by element), vector only. -/
  | mla
  /-- `MLS` (by element), vector only. -/
  | mls
  /-- `SQDMULH` (by element). -/
  | sqdmulh
  /-- `SQRDMULH` (by element). -/
  | sqrdmulh
  /-- `SQRDMLAH` (by element), FEAT_RDM. -/
  | sqrdmlah
  /-- `SQRDMLSH` (by element), FEAT_RDM. -/
  | sqrdmlsh
  /-- `SMLAL{2}` (`unsigned = false`), `UMLAL{2}` (`true`), vector only. -/
  | mlal (unsigned : Bool)
  /-- `SMLSL{2}`, `UMLSL{2}`, vector only. -/
  | mlsl (unsigned : Bool)
  /-- `SMULL{2}`, `UMULL{2}`, vector only. -/
  | mull (unsigned : Bool)
  /-- `SQDMLAL{2}` (by element). -/
  | sqdmlal
  /-- `SQDMLSL{2}` (by element). -/
  | sqdmlsl
  /-- `SQDMULL{2}` (by element). -/
  | sqdmull
  deriving DecidableEq, Repr

/-- Floating-point by-element operations. -/
inductive FpOp where
  | fmla
  | fmls
  | fmul
  | fmulx
  deriving DecidableEq, Repr

/-- Floating-point element precision. -/
inductive Prec where
  /-- Half precision (FEAT_FP16). -/
  | h
  /-- Single precision. -/
  | s
  /-- Double precision. -/
  | d
  deriving DecidableEq, Repr

/-- A decoded by-element instruction. `scalar` selects the scalar class; `q` is the vector `Q` bit
(`true` in the scalar class, where it is fixed and unused). `index` is the element index in `Vm`;
`rm` is the full register number (`0:Rm` for 16-bit elements). -/
inductive Instr where
  /-- Integer forms; `is32` selects 32-bit (`size = 10`) over 16-bit (`size = 01`) elements. -/
  | int (scalar q : Bool) (op : IntOp) (is32 : Bool) (index : BitVec 3) (rm rn rd : VReg)
  /-- `SDOT` (`unsigned = false`) / `UDOT` (by element): `index` selects a 32-bit group of four
  bytes in `Vm`. -/
  | dot (q unsigned : Bool) (index : BitVec 2) (rm rn rd : VReg)
  /-- Floating-point forms. -/
  | fp (scalar q : Bool) (op : FpOp) (prec : Prec) (index : BitVec 3) (rm rn rd : VReg)
  deriving DecidableEq, Repr

/-! ## Decode -/

/-- Integer element index and `Vm` for `size` (shared decode of the integer by-element pages):
`size = 01`: `index = H:L:M`, `m = 0:Rm`; `size = 10`: `index = H:L`, `m = M:Rm`; otherwise
UNDEFINED. Returns `(is32, index, m)`. -/
def intIndex (size : BitVec 2) (h l m : Bool) (rm4 : BitVec 4) : Option (Bool × BitVec 3 × VReg) :=
  if size = 1#2 then
    some (false, BitVec.ofBool h ++ BitVec.ofBool l ++ BitVec.ofBool m, 0#1 ++ rm4)
  else if size = 2#2 then
    some (true, 0#1 ++ BitVec.ofBool h ++ BitVec.ofBool l, BitVec.ofBool m ++ rm4)
  else none

/-- Floating-point element index and `Vm` (`FMLA`/`FMLS`/`FMUL`/`FMULX` (by element)):
`size = 00`: half precision, `index = H:L:M`, `m = 0:Rm`; `size = 1x` (`sz = size<0>`):
`sz:L = 0x` single, `index = H:L`; `sz:L = 10` double, `index = H`; `sz:L = 11` UNDEFINED;
`m = M:Rm`; the vector double-precision form with `Q = 0` is UNDEFINED. `size = 01` is
UNALLOCATED. -/
def fpIndex (scalar q : Bool) (size : BitVec 2) (h l m : Bool) (rm4 : BitVec 4) :
    Option (Prec × BitVec 3 × VReg) :=
  if size = 0#2 then
    some (.h, BitVec.ofBool h ++ BitVec.ofBool l ++ BitVec.ofBool m, 0#1 ++ rm4)
  else if size = 2#2 then
    some (.s, 0#1 ++ BitVec.ofBool h ++ BitVec.ofBool l, BitVec.ofBool m ++ rm4)
  else if size = 3#2 then
    if l || (!scalar && !q) then none
    else some (.d, 0#2 ++ BitVec.ofBool h, BitVec.ofBool m ++ rm4)
  else none

/-- Decoder for the two by-element classes. -/
def decode (w : BitVec 32) : Option Instr :=
  let isVec := (w &&& 0x9f000400#32) == 0x0f000000#32
  let isScalar := (w &&& 0xdf000400#32) == 0x5f000000#32
  if !(isVec || isScalar) then none else
  let scalar := isScalar
  let q := w.getLsbD 30
  let u := w.getLsbD 29
  let size := w.extractLsb' 22 2
  let l := w.getLsbD 21
  let m := w.getLsbD 20
  let rm4 := w.extractLsb' 16 4
  let opcode := w.extractLsb' 12 4
  let h := w.getLsbD 11
  let rn := w.extractLsb' 5 5
  let rd := w.extractLsb' 0 5
  let int (op : IntOp) : Option Instr :=
    (intIndex size h l m rm4).map fun (is32, idx, vm) => .int scalar q op is32 idx vm rn rd
  -- Forms that exist only in the vector class.
  let intV (op : IntOp) : Option Instr := if scalar then none else int op
  let fp (op : FpOp) : Option Instr :=
    (fpIndex scalar q size h l m rm4).map fun (p, idx, vm) => .fp scalar q op p idx vm rn rd
  let dot (unsigned : Bool) : Option Instr :=
    if scalar || size != 2#2 then none
    else some (.dot q unsigned (BitVec.ofBool h ++ BitVec.ofBool l) (BitVec.ofBool m ++ rm4) rn rd)
  match u, opcode.toNat with
  | false, 0x1 => fp .fmla
  | false, 0x2 => intV (.mlal false)
  | false, 0x3 => int .sqdmlal
  | false, 0x5 => fp .fmls
  | false, 0x6 => intV (.mlsl false)
  | false, 0x7 => int .sqdmlsl
  | false, 0x8 => intV .mul
  | false, 0x9 => fp .fmul
  | false, 0xa => intV (.mull false)
  | false, 0xb => int .sqdmull
  | false, 0xc => int .sqdmulh
  | false, 0xd => int .sqrdmulh
  | false, 0xe => dot false
  | true, 0x0 => intV .mla
  | true, 0x2 => intV (.mlal true)
  | true, 0x4 => intV .mls
  | true, 0x6 => intV (.mlsl true)
  | true, 0x9 => fp .fmulx
  | true, 0xa => intV (.mull true)
  | true, 0xd => int .sqrdmlah
  | true, 0xe => dot true
  | true, 0xf => int .sqrdmlsh
  | _, _ => none

/-! ## Capability bits -/

/-- `fpsimd`, plus `ASIMDRDM` for `SQRDMLAH`/`SQRDMLSH` (FEAT_RDM), `ASIMDDP` for `SDOT`/`UDOT`
(FEAT_DotProd), `ASIMDHP` for half precision (FEAT_FP16; the AdvSIMD half-precision level). -/
def reqs : Instr → List HwcapBit
  | .int _ _ op _ _ _ _ _ =>
    if op = .sqrdmlah || op = .sqrdmlsh then fpsimd ++ [Hwcap.ASIMDRDM] else fpsimd
  | .dot .. => fpsimd ++ [Hwcap.ASIMDDP]
  | .fp _ _ _ prec _ _ _ _ => if prec = .h then fpsimd ++ [Hwcap.ASIMDHP] else fpsimd

/-! ## Execution -/

/-- Mask of the low `esize` bits. -/
def laneMask (esize : Nat) : BitVec 128 := (1#128 <<< esize) - 1#128

/-- Build a vector from `n` lanes of `esize` bits: lane `e` is the low `esize` bits of `f e`; the
bits above lane `n - 1` are zero. -/
def buildLanes (n esize : Nat) (f : Nat → BitVec 128) : BitVec 128 :=
  (List.range n).foldl (fun acc e => acc ||| ((f e &&& laneMask esize) <<< (e * esize))) 0#128

/-- `FPSR.QC` if some lane `e < n` saturates. -/
def qcOf (n : Nat) (sat : Nat → Bool) : BitVec 32 :=
  if (List.range n).any sat then fpsrQC else 0#32

/-- ASL `FPMulX` (`FPCR = 0`): as `FPMul`, except that infinity times zero is `±2.0`
(`FPTwo(sign1 EOR sign2)`) with no exception. -/
def fpMulX (fmt : FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some res => res
  | none =>
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf _, .zero _ | .zero _, .inf _ =>
      (BitVec.ofNat fmt.width (fmt.packNat (a.msb != b.msb) (fmt.bias.toNat + 1) 0), 0#32)
    | _, _ => fpMul fmt .RNE a b

/-- IEEE-754 half precision (`binary16`: 5 exponent bits, 10 fraction bits). -/
def fpFormat16 : FpFormat := { expBits := 5, fracBits := 10 }

/-- Format and element size of a precision. -/
def Prec.fmt : Prec → FpFormat
  | .h => fpFormat16
  | .s => fpFormat32
  | .d => fpFormat64

def Prec.esize : Prec → Nat
  | .h => 16
  | .s => 32
  | .d => 64

/-- One floating-point element (`FMLA`/`FMLS`/`FMUL`/`FMULX` (by element)): `d` is
`Elem[operand3, e]`, `a` is `Elem[operand1, e]`, `b` the indexed element. `FMLS` negates
`element1` (`FPNeg`, `FPCR.AH = 0`) and then computes `FPMulAdd(d, -a, b)`. Returns the result
(zero-extended) and the IEEE flags. -/
def fpElem (fmt : FpFormat) (op : FpOp) (d a b : BitVec 128) : BitVec 128 × BitVec 32 :=
  let d' : BitVec fmt.width := d.truncate fmt.width
  let a' : BitVec fmt.width := a.truncate fmt.width
  let b' : BitVec fmt.width := b.truncate fmt.width
  let r : BitVec fmt.width × BitVec 32 :=
    match op with
    | .fmla => fpFma fmt .RNE d' a' b'
    | .fmls => fpFma fmt .RNE d' (fpNeg fmt a') b'
    | .fmul => fpMul fmt .RNE a' b'
    | .fmulx => fpMulX fmt a' b'
  (r.1.zeroExtend 128, r.2)

/-- Integer forms. Returns the value written to `V[d]` (128 bits, zero above `datasize`) and the
`FPSR` bits to OR in (`some` for the saturating forms, as v1 does for `QC`). -/
def evalInt (scalar q : Bool) (op : IntOp) (is32 : Bool) (index : BitVec 3)
    (vd vn vm : BitVec 128) : BitVec 128 × Option (BitVec 32) :=
  let esize := if is32 then 32 else 16
  -- `element2 = Elem[V[m, idxdsize], index, esize]`.
  let el2 := getSimdLane vm esize index.toNat
  let s2 := simdLaneSInt esize el2
  -- Same-width forms: `elements = datasize DIV esize` (`datasize = esize` for scalar).
  let n := if scalar then 1 else (if q then 128 else 64) / esize
  let a (e : Nat) : BitVec 128 := getSimdLane vn esize e
  let dl (e : Nat) : BitVec 128 := getSimdLane vd esize e
  -- Long forms: `operand1 = Vpart[n, part]`, `part = UInt(Q)` (`datasize = 64`); scalar: one
  -- element of `V[n]`.
  let nl := if scalar then 1 else 64 / esize
  let vn1 : BitVec 128 := if !scalar && q then vn >>> 64 else vn
  let dsz := 2 * esize
  let el1 (unsigned : Bool) (e : Nat) : Int :=
    let x := getSimdLane vn1 esize e
    if unsigned then simdLaneUInt esize x else simdLaneSInt esize x
  let el2i (unsigned : Bool) : Int := if unsigned then simdLaneUInt esize el2 else s2
  let wide (e : Nat) : Int := simdLaneSInt dsz (getSimdLane vd dsz e)
  match op with
  -- `MUL`/`MLA`/`MLS` (by element): `product = (element1 * element2)<esize-1:0>`.
  | .mul => (buildLanes n esize fun e => a e * el2, none)
  | .mla => (buildLanes n esize fun e => dl e + a e * el2, none)
  | .mls => (buildLanes n esize fun e => dl e - a e * el2, none)
  -- `SQDMULH`/`SQRDMULH` (by element):
  -- `(Elem[result, e], sat) = SignedSatQ((2 * element1 * element2 + round_const) >> esize, esize)`.
  | .sqdmulh | .sqrdmulh =>
    let r (e : Nat) : Int :=
      aslRShr (2 * simdLaneSInt esize (a e) * s2) esize (op = .sqrdmulh)
    (buildLanes n esize (fun e => aslSignedSat esize (r e)),
     some (qcOf n fun e => aslSignedSatFlag esize (r e)))
  -- `SQRDMLAH`/`SQRDMLSH` (by element):
  -- `accum = (element3 << esize) ± 2 * (element1 * element2) + (1 << (esize - 1))`,
  -- `SignedSatQ(accum >> esize, esize)`.
  | .sqrdmlah | .sqrdmlsh =>
    let r (e : Nat) : Int :=
      let p := 2 * (simdLaneSInt esize (a e) * s2)
      let e3 := simdLaneSInt esize (dl e) * Int.ofNat (1 <<< esize)
      aslRShr (if op = .sqrdmlsh then e3 - p else e3 + p) esize true
    (buildLanes n esize (fun e => aslSignedSat esize (r e)),
     some (qcOf n fun e => aslSignedSatFlag esize (r e)))
  -- `SMLAL`/`UMLAL`/`SMLSL`/`UMLSL`/`SMULL`/`UMULL` (by element):
  -- `product = (element1 * element2)<2*esize-1:0>`, `Elem[operand3, e, 2*esize] ± product`.
  | .mlal u =>
    (buildLanes nl dsz fun e => intToSimdLane dsz (wide e + el1 u e * el2i u), none)
  | .mlsl u =>
    (buildLanes nl dsz fun e => intToSimdLane dsz (wide e - el1 u e * el2i u), none)
  | .mull u =>
    (buildLanes nl dsz fun e => intToSimdLane dsz (el1 u e * el2i u), none)
  -- `SQDMULL` (by element): `SignedSatQ(2 * element1 * element2, 2 * esize)`.
  | .sqdmull =>
    let p (e : Nat) : Int := 2 * el1 false e * s2
    (buildLanes nl dsz (fun e => aslSignedSat dsz (p e)),
     some (qcOf nl fun e => aslSignedSatFlag dsz (p e)))
  -- `SQDMLAL`/`SQDMLSL` (by element):
  -- `(product, sat1) = SignedSatQ(2 * element1 * element2, 2 * esize)`;
  -- `accum = SInt(Elem[operand3, e, 2*esize]) ± SInt(product)`;
  -- `(Elem[result, e, 2*esize], sat2) = SignedSatQ(accum, 2 * esize)`; `QC` if `sat1 || sat2`.
  | .sqdmlal | .sqdmlsl =>
    let p (e : Nat) : Int := 2 * el1 false e * s2
    let pSat (e : Nat) : Int := simdLaneSInt dsz (aslSignedSat dsz (p e))
    let acc (e : Nat) : Int := if op = .sqdmlsl then wide e - pSat e else wide e + pSat e
    (buildLanes nl dsz (fun e => aslSignedSat dsz (acc e)),
     some (qcOf nl fun e => aslSignedSatFlag dsz (p e) || aslSignedSatFlag dsz (acc e)))

/-- `SDOT`/`UDOT` (by element): for each 32-bit element `e`,
`res = Elem[operand3, e, 32] + Σ_{i<4} Int(Elem[operand1, 4*e+i, 8]) * Int(Elem[operand2, 4*index+i, 8])`
(modulo `2^32`). -/
def evalDot (q unsigned : Bool) (index : BitVec 2) (vd vn vm : BitVec 128) : BitVec 128 :=
  let n := if q then 4 else 2
  let byte (v : BitVec 128) (i : Nat) : Int :=
    let x := getSimdLane v 8 i
    if unsigned then simdLaneUInt 8 x else simdLaneSInt 8 x
  buildLanes n 32 fun e =>
    let dot : Int := (List.range 4).foldl
      (fun acc i => acc + byte vn (4 * e + i) * byte vm (4 * index.toNat + i)) 0
    intToSimdLane 32 (simdLaneUInt 32 (getSimdLane vd 32 e) + dot)

/-- Floating-point forms: `FMLA`/`FMLS`/`FMUL`/`FMULX` (by element). Returns the value written to
`V[d]` and the IEEE flags of all elements. -/
def evalFp (scalar q : Bool) (op : FpOp) (prec : Prec) (index : BitVec 3)
    (vd vn vm : BitVec 128) : BitVec 128 × BitVec 32 :=
  let esize := prec.esize
  let n := if scalar then 1 else (if q then 128 else 64) / esize
  let el2 := getSimdLane vm esize index.toNat
  let r (e : Nat) := fpElem prec.fmt op (getSimdLane vd esize e) (getSimdLane vn esize e) el2
  (buildLanes n esize (fun e => (r e).1),
   (List.range n).foldl (fun acc e => acc ||| (r e).2) 0#32)

/-- Value written to `V[d]` and `FPSR` bits to OR in. -/
def eval (i : Instr) (vd vn vm : BitVec 128) : BitVec 128 × Option (BitVec 32) :=
  match i with
  | .int scalar q op is32 index _ _ _ => evalInt scalar q op is32 index vd vn vm
  | .dot q unsigned index _ _ _ => (evalDot q unsigned index vd vn vm, none)
  | .fp scalar q op prec index _ _ _ =>
    let (r, f) := evalFp scalar q op prec index vd vn vm
    (r, some f)

/-- `(Vm, Vn, Vd)`. -/
def Instr.regs : Instr → VReg × VReg × VReg
  | .int _ _ _ _ _ rm rn rd => (rm, rn, rd)
  | .dot _ _ _ rm rn rd => (rm, rn, rd)
  | .fp _ _ _ _ _ rm rn rd => (rm, rn, rd)

/-- Execute: write `V[d]`, accumulate `FPSR`, advance `PC`. -/
def exec (i : Instr) (s : State) : State :=
  let (rm, rn, rd) := i.regs
  let (res, flags) := eval i (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm)
  let s' := s.writeVReg128 rd res
  (match flags with
   | some f => s'.orFpsr f
   | none => s').advancePC

end SimdElem

/-- The by-element extension: AdvSIMD vector and scalar x indexed element. -/
def simdElem : Ext where
  Instr := SimdElem.Instr
  decode := SimdElem.decode
  reqs := SimdElem.reqs
  exec := SimdElem.exec

end Arm64.V2


