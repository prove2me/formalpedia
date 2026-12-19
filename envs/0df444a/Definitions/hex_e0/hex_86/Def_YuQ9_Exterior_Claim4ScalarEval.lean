-- Prove2me | Definitions.hex_e0.hex_86.Def_YuQ9_Exterior_Claim4ScalarEval
-- name    : YuQ9_Exterior_Claim4ScalarEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:55:17.100219+00:00
-- url     : https://prove2.me/theorems/e0869613-ece5-5ef8-9925-e8e1d96403bb
-- title:
--   YuQ9.Exterior.Claim4ScalarEval: verbatim lift of upstream YuQ9/Exterior/Claim4ScalarEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Exterior/Claim4ScalarEval.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 32 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_47.hex_39.Def_YuQ9_Ell_PolySOSEval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim4ScalarEval`: Pure-Kernel Exact Rational Verifier for Claim 4 Scalar Bands

Pure Lean 4 `Init` only (imports ONLY `YuQ9.Ell.PolySOSEval`, ZERO Mathlib imports) so all
`62` scalar Claim 4 interval checks (`[3/20, 1/4]` and `[42/100, 99/100]`) execute under
`decide +kernel` at GMP speed.

Each box certificate verifies:
1. Valid correlation sub-interval `0 ≤ rLo < rHi ≤ 1` and nonnegative dual weights
   `cU2, cDiff, cU4, cU6 ≥ 0` (with `3 rHi² ≤ 1` if `cU4 > 0` and `5 rHi² ≤ 1` if `cU6 > 0`),
   plus Lorenz hinge cuts `(tau, w, uBound)` with `1/2 ≤ tau < 1`, `w ≥ 0`.
2. Strict expectation gap `< 0`:
     `nu + cU2 · s₂(rHi) + cDiff · (2/5) · max_{r ∈ [rLo, rHi]} r²(1 - r)`
     `+ cU4 · s₂,₄(rHi)² + cU6 · s₂,₆(rHi)³ + ∑_j w_j · uBound_j < F₉(rLo)`,
   where `s₂(r) = (2/5) r² + (3/5) r⁴`, `s₂,₄(r) = 3(2/5) r² + 9(3/5) r⁴`,
   `s₂,₆(r) = 5(2/5) r² + 25(3/5) r⁴`, and `F₉(t) = 36 t² + 126 t⁴ + 84 t⁶ + 9 t⁸`.
3. Pointwise nonnegativity on `u ∈ [0, 1]` of
     `nu + cU2 u² + cDiff (u² - rHi² u) + cU4 u⁴ + cU6 u⁶`
     `+ ∑_j (w_j / 2) max((1 + u)/2 - tau_j, 0) - F₉(u) ≥ 0`,
   split across contiguous rational segments `[ua, ub]` with no hinge knot `2 tau_j - 1`
   strictly inside `(ua, ub)`, each segment certified via exact 1D Bernstein (`checkPolyNonnegIcc`).
-/

namespace YuQ9.Exterior.Claim4ScalarEval

open YuQ9.Ell.PolySOSEval

/-! ## 1. Exact Positive-Denominator Rationals (`QRat`) -/

/-- Exact rational `num / den` (valid when `0 < den`). -/
structure QRat where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

def qOfInt (z : Int) : QRat := ⟨z, 1⟩
def qZero : QRat := ⟨0, 1⟩
def qOne : QRat := ⟨1, 1⟩

def qValid (x : QRat) : Bool := Nat.blt 0 x.den

/-- Reduce `num / den` by `gcd(|num|, den)` (keeping `den > 0`). -/
def qNorm (x : QRat) : QRat :=
  if Nat.blt 0 x.den then
    let g := Nat.gcd x.num.natAbs x.den
    if Nat.blt 1 g then
      ⟨x.num / Int.ofNat g, x.den / g⟩
    else x
  else x

def qAdd (a b : QRat) : QRat :=
  qNorm ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩

def qSub (a b : QRat) : QRat :=
  qNorm ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩

def qMul (a b : QRat) : QRat :=
  qNorm ⟨a.num * b.num, a.den * b.den⟩

def qSq (a : QRat) : QRat := qMul a a

def qCube (a : QRat) : QRat := qMul (qSq a) a

def qLe (a b : QRat) : Bool :=
  band (qValid a) (band (qValid b) (intLe (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)))

def qLt (a b : QRat) : Bool :=
  band (qValid a) (band (qValid b) (intLt (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)))

def qEq (a b : QRat) : Bool :=
  band (qValid a) (band (qValid b) (intEq (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)))

def qNonneg (a : QRat) : Bool :=
  band (qValid a) (intNonneg a.num)

def qPos (a : QRat) : Bool :=
  band (qValid a) (intPos a.num)

def qMax (a b : QRat) : QRat :=
  if qLe a b then b else a

/-- Exact `F₉(t) = 36 t² + 126 t⁴ + 84 t⁶ + 9 t⁸` in `QRat`. -/
def f9Q (t : QRat) : QRat :=
  let t2 := qSq t
  let p1 := qAdd ⟨84, 1⟩ (qMul ⟨9, 1⟩ t2)
  let p2 := qAdd ⟨126, 1⟩ (qMul t2 p1)
  let p3 := qAdd ⟨36, 1⟩ (qMul t2 p2)
  qMul t2 p3

/-! ## 2. Exact Claim 4 Scalar Box Certificate & Checker -/

/-- One Lorenz hinge cut `(w / 2) · max((1 + u)/2 - tau, 0)` with certified upper bound
`uBound ≥ U_Φ(tau; 1/2)` (checked separately via `PolySOS` or `SqrtIdealSOS` at `r_anc ≥ rHi`). -/
structure LorCutCert where
  tau : QRat
  w : QRat
  uBound : QRat
  deriving Repr

/-- One polynomial segment `[uaNum / segDen, ubNum / segDen] ⊆ [0, 1]` certified via `BTree`. -/
structure SegCert where
  uaNum : Int
  ubNum : Int
  segDen : Nat
  tree : BTree
  deriving Repr

/-- Complete exact rational dual certificate for one Claim 4 scalar interval `[rLo, rHi]`. -/
structure Claim4BoxCert where
  rLo : QRat
  rHi : QRat
  nu : QRat
  cU2 : QRat
  cDiff : QRat
  cU4 : QRat
  cU6 : QRat
  lorenz : List LorCutCert
  segs : List SegCert
  deriving Repr

/-- Exact `Nat.lcm` of denominators of a list of `QRat`s (starting from `acc > 0`). -/
def qListLcm (acc : Nat) : List QRat → Nat
  | [] => acc
  | q :: qs => qListLcm (Nat.lcm acc q.den) qs

/-- Scale `q : QRat` by `D` assuming `q.den ∣ D`: returns `q.num * (D / q.den)`. -/
def qScaleToDen (D : Nat) (q : QRat) : Int :=
  withInt (q.num * Int.ofNat (D / q.den)) id

/-- Check that every Lorenz cut has `1/2 ≤ tau < 1`, `w ≥ 0`, `uBound ≥ 0`. -/
def checkLorCuts : List LorCutCert → Bool
  | [] => true
  | c :: cs =>
    band (qLe ⟨1, 2⟩ c.tau)
      (band (qLt c.tau qOne)
        (band (qNonneg c.w)
          (band (qNonneg c.uBound)
            (checkLorCuts cs))))

/-- Sum `∑_j w_j · uBound_j` in `QRat`. -/
def sumLorRhs : List LorCutCert → QRat
  | [] => qZero
  | c :: cs => qAdd (qMul c.w c.uBound) (sumLorRhs cs)

/-- Upper bound on `max_{r ∈ [rLo, rHi]} r² (1 - r)` in `QRat`. -/
def r2OneSubRMax (rLo rHi : QRat) : QRat :=
  let vLo := qMul (qSq rLo) (qSub qOne rLo)
  let vHi := qMul (qSq rHi) (qSub qOne rHi)
  let m0 := qMax vLo vHi
  if band (qLe rLo ⟨2, 3⟩) (qLe ⟨2, 3⟩ rHi) then qMax m0 ⟨4, 27⟩ else m0

/-- Check strict expectation gap `< 0` on `[rLo, rHi]` for `W₁ ≤ 2/5`. -/
def checkExpectGap (bx : Claim4BoxCert) : Bool :=
  let rh2 := qSq bx.rHi
  let rh4 := qSq rh2
  let s2 := qAdd (qMul ⟨2, 5⟩ rh2) (qMul ⟨3, 5⟩ rh4)
  let r2m := r2OneSubRMax bx.rLo bx.rHi
  let diffRhs := qMul bx.cDiff (qMul ⟨2, 5⟩ r2m)
  let s2_4 := qAdd (qMul ⟨6, 5⟩ rh2) (qMul ⟨27, 5⟩ rh4)
  let u4Rhs := qMul bx.cU4 (qSq s2_4)
  let s2_6 := qAdd (qMul ⟨2, 1⟩ rh2) (qMul ⟨15, 1⟩ rh4)
  let u6Rhs := qMul bx.cU6 (qCube s2_6)
  let lorRhs := sumLorRhs bx.lorenz
  let totalRhs := qAdd bx.nu (qAdd (qMul bx.cU2 s2) (qAdd diffRhs (qAdd u4Rhs (qAdd u6Rhs lorRhs))))
  qLt totalRhs (f9Q bx.rLo)

/-- Check that no active Lorenz knot `2 * tau - 1` falls strictly inside `(ua, ub)`,
and accumulate the active affine contribution `(w / 2) * ((1 + u)/2 - tau) = w*(1 - 2*tau)/4 + (w/4)*u`
into `(c0, c1)`! -/
def accumActiveLor (ua ub : QRat) : List LorCutCert → QRat × QRat × Bool
  | [] => (qZero, qZero, true)
  | c :: cs =>
    let (a0, a1, ok) := accumActiveLor ua ub cs
    if !ok then (a0, a1, false)
    else
      let knot := qSub (qMul ⟨2, 1⟩ c.tau) qOne
      if qLe knot ua then
        -- Active on all of `[ua, ub]`: add `(w / 4) * (1 - 2 * tau) + (w / 4) * u`
        let c0 := qMul c.w (qMul ⟨1, 4⟩ (qSub qOne (qMul ⟨2, 1⟩ c.tau)))
        let c1 := qMul c.w ⟨1, 4⟩
        (qAdd a0 c0, qAdd a1 c1, true)
      else if qLe ub knot then
        -- Inactive on all of `[ua, ub]`
        (a0, a1, true)
      else
        -- Knot strictly inside `(ua, ub)` — invalid split!
        (a0, a1, false)

/-- Check one segment `[ua, ub]` by clearing denominators to `D = lcm(dens)` and calling
`checkPolyNonnegIcc` on the degree-8 integer polynomial. -/
def checkSeg (bx : Claim4BoxCert) (seg : SegCert) : Bool :=
  if !Nat.blt 0 seg.segDen then false
  else if !intLt seg.uaNum seg.ubNum then false
  else
    let ua : QRat := ⟨seg.uaNum, seg.segDen⟩
    let ub : QRat := ⟨seg.ubNum, seg.segDen⟩
    let (lor0, lor1, okLor) := accumActiveLor ua ub bx.lorenz
    if !okLor then false
    else
      -- Build exact rational coefficients `[p0, p1, p2, 0, p4, 0, p6, 0, p8]`
      let p0 := qAdd bx.nu lor0
      let p1 := qSub lor1 (qMul bx.cDiff (qSq bx.rHi))
      let p2 := qSub (qAdd bx.cU2 bx.cDiff) ⟨36, 1⟩
      let p4 := qSub bx.cU4 ⟨126, 1⟩
      let p6 := qSub bx.cU6 ⟨84, 1⟩
      let p8 : QRat := ⟨-9, 1⟩
      let qs := [p0, p1, p2, p4, p6, p8]
      let D := qListLcm 1 qs
      let i0 := qScaleToDen D p0
      let i1 := qScaleToDen D p1
      let i2 := qScaleToDen D p2
      let i4 := qScaleToDen D p4
      let i6 := qScaleToDen D p6
      let i8 := qScaleToDen D p8
      let poly : List Int := [i0, i1, i2, 0, i4, 0, i6, 0, i8]
      checkPolyNonnegIcc seg.uaNum seg.ubNum seg.segDen poly seg.tree

/-- Check that `segs` is a contiguous partition of `[cur, 1]` and each segment passes `checkSeg`. -/
def checkSegsFrom (bx : Claim4BoxCert) (cur : QRat) : List SegCert → Bool
  | [] => qEq cur qOne
  | seg :: rest =>
    let ua : QRat := ⟨seg.uaNum, seg.segDen⟩
    let ub : QRat := ⟨seg.ubNum, seg.segDen⟩
    band (qEq cur ua)
      (band (checkSeg bx seg)
        (checkSegsFrom bx ub rest))

/-- Complete pure-kernel verifier for one Claim 4 scalar box certificate. -/
def checkClaim4Box (bx : Claim4BoxCert) : Bool :=
  let okR := band (qNonneg bx.rLo) (band (qLt bx.rLo bx.rHi) (qLe bx.rHi qOne))
  let okW := band (qValid bx.nu)
    (band (qNonneg bx.cU2)
      (band (qNonneg bx.cDiff)
        (band (qNonneg bx.cU4) (qNonneg bx.cU6))))
  let okU4 := if qPos bx.cU4 then qLe (qMul ⟨3, 1⟩ (qSq bx.rHi)) qOne else true
  let okU6 := if qPos bx.cU6 then qLe (qMul ⟨5, 1⟩ (qSq bx.rHi)) qOne else true
  band okR
    (band okW
      (band okU4
        (band okU6
          (band (checkLorCuts bx.lorenz)
            (band (checkExpectGap bx)
              (checkSegsFrom bx qZero bx.segs))))))

/-- Check that a list of `Claim4BoxCert`s forms a contiguous cover of `[cur, target]`
and every box passes `checkClaim4Box`. -/
def checkClaim4Band (cur target : QRat) : List Claim4BoxCert → Bool
  | [] => qEq cur target
  | bx :: rest =>
    band (qEq cur bx.rLo)
      (band (checkClaim4Box bx)
        (checkClaim4Band bx.rHi target rest))

end YuQ9.Exterior.Claim4ScalarEval


