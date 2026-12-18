-- Prove2me | Definitions.hex_01.hex_72.Def_YuQ9_Cert_Base97SoundRows
-- name    : YuQ9_Cert_Base97SoundRows
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:22:47.250249+00:00
-- url     : https://prove2.me/theorems/0172955a-d3c7-5e4b-b701-9d48f5f38386
-- title:
--   YuQ9.Cert.Base97SoundRows: verbatim lift of upstream YuQ9/Cert/Base97SoundRows.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97SoundRows.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 13 public constants, 7 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1940-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_e4.hex_c9.Def_YuQ9_Cert_Base97SoundExcl
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97SoundRows`: Real Semantics, Reflection Invariance & Expectation Soundness of All Active Base97 / HC / RHC Rows

Defines exact real semantics (`eqPolyReal`, `eqRhsReal`, `rowPolyReal`, `rowRhsReal`) for the
5 equalities `h₀..h₄` and all 102 active Base97 / HC / RHC rows (`0..37, 40..66, 76..96, 99..114`),
proves reflection invariance (`eqPolyReal_reflect`, `rowPolyReal_reflect`), and proves master
expectation soundness (`E_eqPolyReal`, `E_rowPolyReal_le`) directly against
`YuQ9.Base97.{Equalities,CoreRows,Rows}`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Sound

open YuHalf.Cert YuQ9.Cert.Base97Eval QStab YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.Stein

/-! ## 1. Exact Real Semantics for Equalities (`h₀..h₄`) & Active Rows (`0..114`) -/

/-- Exact real polynomial of equality `h_j` (`j ∈ 0..4`) at `(r, c, d, a, b, y)`. -/
noncomputable def eqPolyReal (r c d a b y : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b - d
  | 2 => c * y - y ^ 2
  | 3 => a * y - r * y ^ 2
  | 4 => ((a - r ^ 3 * c) * y ^ 3 - r * (1 - r ^ 2) * y ^ 4) / 3
  | _ => 0

/-- Exact RHS of equality `h_j` (`1` for `j = 0`, `0` for `j = 1..4`). -/
def eqRhsReal : ℕ → ℝ
  | 0 => 1
  | _ => 0

lemma eqPolyReal_reflect (r c d a b y : ℝ) (j : ℕ) :
    eqPolyReal r (-c) d (-a) b (-y) j = eqPolyReal r c d a b y j := by
  rcases j with _ | _ | _ | _ | _ | _ <;> (simp only [eqPolyReal]; try ring)

theorem E_eqPolyReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (r : ℝ) {j : ℕ} (hj : j ≤ 4) :
    E (fun z => eqPolyReal r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z) j) = eqRhsReal j := by
  interval_cases j
  · exact E_const 1
  · exact S.eq_h1 r
  · exact S.eq_h2
  · exact S.eq_h3 r
  · exact S.eq_h4 r

/-- Real McCormick corner `(B0, V0, σ)` for Rows `7..10`. -/
noncomputable def mcCormickReal (bp : BoxParams) : ℕ → ℝ × ℝ × ℝ
  | 7 => (ratReal bp.bLo, ratReal bp.vLo, 1)
  | 8 => (ratReal bp.bHi, ratReal bp.vHi, 1)
  | 9 => (ratReal bp.bLo, ratReal bp.vHi, -1)
  | _ => (ratReal bp.bHi, ratReal bp.vLo, -1)

/-- Real `(z, B0, V0)` for coupled `(d, Y²)` Rows `26..33`. -/
noncomputable def coupledDY2Real (bp : BoxParams) : ℕ → ℝ × ℝ × ℝ
  | 26 => (1 / 2, ratReal bp.bLo, ratReal bp.vLo)
  | 27 => (1 / 2, ratReal bp.bHi, ratReal bp.vHi)
  | 28 => (1,     ratReal bp.bLo, ratReal bp.vLo)
  | 29 => (1,     ratReal bp.bHi, ratReal bp.vHi)
  | 30 => (2,     ratReal bp.bLo, ratReal bp.vLo)
  | 31 => (2,     ratReal bp.bHi, ratReal bp.vHi)
  | 32 => (-1,    ratReal bp.bLo, ratReal bp.vHi)
  | _  => (-1,    ratReal bp.bHi, ratReal bp.vLo)

/-- Real `z` for coupled `(c, Y³)` Rows `34..37`. -/
noncomputable def coupledCY3Real : ℕ → ℝ
  | 34 => 1 / 8
  | 35 => 1 / 4
  | 36 => 1 / 2
  | _  => 1

/-- Real `(z3, z5)` for chaos Rows `58..66`. -/
noncomputable def chaosZ3Z5Real (idx : ℕ) : ℝ × ℝ :=
  let off := idx - 58
  let z3 : ℝ := match off / 3 with | 0 => 1 / 8 | 1 => 1 / 4 | _ => 1 / 2
  let z5 : ℝ := match off % 3 with | 0 => -1 / 32 | 1 => -1 / 16 | _ => -1 / 8
  (z3, z5)

/-- Real polynomial `P_idx(r; c, d, a, b, y)` for every active Base97 / HC / RHC row `idx ∈ 0..114`
matching `YuQ9.Base97.{CoreRows,Rows}` verbatim! -/
noncomputable def rowPolyReal (bp : BoxParams) (idx : ℕ) (r c d a b y : ℝ) : ℝ :=
  let Blo := ratReal bp.bLo; let Bhi := ratReal bp.bHi
  let Vlo := ratReal bp.vLo; let Vhi := ratReal bp.vHi
  let Bm := (Blo + Bhi) / 2; let Vm := (Vlo + Vhi) / 2
  if idx = 0 then d
  else if idx = 1 then -d
  else if idx = 2 then y ^ 2
  else if idx = 3 then -y ^ 2
  else if idx = 4 then y ^ 2 + d
  else if idx = 5 then y ^ 2 + 2 * Bm * d
  else if idx = 6 then -y ^ 2 - (Blo + Bhi) * d
  else if idx ≤ 10 then
    let (B0, V0, sig) := mcCormickReal bp idx
    sig * (-(b - r ^ 2 * d) * y ^ 2 + (1 - r ^ 2) * (B0 * y ^ 2 + V0 * d))
  else if idx = 11 then a ^ 2 - r ^ 2 * (1 - r ^ 2) * y ^ 2 + r ^ 4 * d
  else if idx = 12 then a ^ 2 - r ^ 2 * (c * a) - r ^ 2 * (1 - r) * y ^ 2
  else if idx = 13 then b ^ 2 - r * (d * b) - (1 - r) * CB Blo Bhi d
  else if idx = 14 then
    (1 / 4 : ℝ) * ((1 - b) ^ 2 + a ^ 2 - r * ((1 - d) * (1 - b) + c * a) -
      (1 - r) * (1 - 2 * d + CB Blo Bhi d))
  else if idx = 15 then
    a ^ 2 + r ^ 2 * b ^ 2 - r ^ 2 * (c * a + r * (d * b)) - r ^ 2 * (1 - r) * (CB Blo Bhi d + y ^ 2)
  else if idx = 16 then
    a ^ 2 + r ^ 2 * b ^ 2 - r ^ 2 * (1 - r ^ 2) * (CB Blo Bhi d + y ^ 2)
  else if idx ≤ 21 then
    let j := idx - 15
    y ^ (2 * j) / Rows.dfactOdd j - secSlope Vlo Vhi j * y ^ 2
  else if idx = 22 then -y ^ 4 + (6 * Vm - 2 * Bhi ^ 2) * y ^ 2
  else if idx = 23 then -y ^ 4 + 2 * Vm * y ^ 2
  else if idx = 24 then (1 / 15 : ℝ) * (-y ^ 6 + 15 * Vlo * y ^ 4 - 30 * secSlope Vlo Vhi 3 * y ^ 2)
  else if idx = 25 then
    (1 / 15 : ℝ) * (y ^ 6 + (8 * Blo ^ 2 - 15 * Vhi) * y ^ 4 +
      (90 * Vm ^ 2 - 24 * Bhi ^ 2 * secSlope Vlo Vhi 2) * y ^ 2)
  else if idx ≤ 33 then
    let (z, B0, V0) := coupledDY2Real bp idx
    let k := r ^ 3 * (1 - r)
    b ^ 2 - r * (d * b) - (1 - r) * CB Blo Bhi d -
      k * (2 * z * (d * y ^ 2 - B0 * y ^ 2 - V0 * d + B0 * V0) + z ^ 2 * (y ^ 4 - 2 * Vm * y ^ 2 + Vm ^ 2))
  else if idx ≤ 37 then
    let z := coupledCY3Real idx
    let k := r ^ 5 * (1 - r)
    let V3up := (3 / 4 : ℝ) * (y ^ 6 - 3 * Vlo * y ^ 4 + 2 * secSlope Vlo Vhi 3 * y ^ 2 + 2 * secInt Vlo Vhi 3)
    a ^ 2 - r ^ 2 * (c * a) - r ^ 2 * (1 - r) * y ^ 2 - k * (2 * z * (c * y ^ 3 - y ^ 4) + z ^ 2 * V3up)
  else if idx < 40 then 0
  else if idx ≤ 49 then
    let off := idx - 40
    let k := hc40K (off / 2)
    let e := hcExpReal bp k
    if off % 2 = 0 then
      let m := secLinSlope Blo Bhi (((1 - Blo) / 2) ^ e) (((1 - Bhi) / 2) ^ e)
      (((1 - b + a) / 2) ^ k + ((1 - b - a) / 2) ^ k) / 2 - m * d
    else
      let m := secLinSlope Blo Bhi (Blo ^ e) (Bhi ^ e)
      b ^ k - m * d
  else if idx = 50 then
    let k := r ^ 3 * (1 - r ^ 2)
    let qa := (a - r ^ 5 * c) * y ^ 5 - 10 * k * Vm * c * y ^ 3 +
      (5 / 2 : ℝ) * k * Vm * y ^ 4 - (1 / 2 : ℝ) * r * (1 - r ^ 2) * (2 - 3 * r ^ 2) * y ^ 6
    (1 / 15 : ℝ) * (qa - 15 * k * secSlope Vlo Vhi 3 * y ^ 2)
  else if idx = 51 then
    let k := r ^ 3 * (1 - r ^ 2)
    let qa := (a - r ^ 5 * c) * y ^ 5 - 10 * k * Vm * c * y ^ 3 +
      (5 / 2 : ℝ) * k * Vm * y ^ 4 - (1 / 2 : ℝ) * r * (1 - r ^ 2) * (2 - 3 * r ^ 2) * y ^ 6
    (1 / 15 : ℝ) * (-qa + 45 * k * Vm ^ 2 * y ^ 2)
  else if idx = 52 then
    let k2 := r ^ 2 * (1 - r ^ 2)
    let hs := (1 - r ^ 2) * (1 - 3 * r ^ 2)
    let qb := (b - r ^ 4 * d) * y ^ 4 - 6 * k2 * Vm * d * y ^ 2 - Bm * hs * y ^ 4
    (1 / 3 : ℝ) * (qb - 6 * k2 * Bhi * secSlope Vlo Vhi 2 * y ^ 2)
  else if idx = 53 then
    let k2 := r ^ 2 * (1 - r ^ 2)
    let hs := (1 - r ^ 2) * (1 - 3 * r ^ 2)
    let qb := (b - r ^ 4 * d) * y ^ 4 - 6 * k2 * Vm * d * y ^ 2 - Bm * hs * y ^ 4
    (1 / 3 : ℝ) * (-qb + 12 * k2 * Blo * Vm * y ^ 2)
  else if idx = 54 then
    -y ^ 6 / Rows.dfactOdd 3 + (3 * Vm ^ 2 - 2 * Bhi ^ 2 * secSlope Vlo Vhi 2) * y ^ 2
  else if idx ≤ 57 then
    let j := idx - 51
    let cj : ℝ := (j.choose 2 : ℝ)
    (-(y ^ (2 * j)) / Rows.dfactOdd j) + ((j : ℝ) * Vm ^ (j - 1) - cj * Bhi ^ 2 * secSlope Vlo Vhi (j - 1)) * y ^ 2
  else if idx ≤ 66 then
    let (z3, z5) := chaosZ3Z5Real idx
    let k3 := r ^ 5 * (1 - r)
    let k5 := r ^ 7 * (1 - r ^ 3)
    let V3up := (3 / 4 : ℝ) * (y ^ 6 - 3 * Vlo * y ^ 4 + 2 * secSlope Vlo Vhi 3 * y ^ 2 + 2 * secInt Vlo Vhi 3)
    let V5up := 120 * (secSlope Vlo Vhi 5 * y ^ 2 + secInt Vlo Vhi 5)
    let C5lo := c * y ^ 5 - 10 * Vm * c * y ^ 3 + (5 / 2 : ℝ) * Vm * y ^ 4 + (3 / 2 : ℝ) * y ^ 6 -
      15 * (secSlope Vlo Vhi 3 * y ^ 2 + secInt Vlo Vhi 3) - eaReal bp
    (a ^ 2 - r ^ 2 * (c * a) - r ^ 2 * (1 - r) * y ^ 2) -
      k3 * (2 * z3 * (c * y ^ 3 - y ^ 4) + z3 ^ 2 * V3up) -
      k5 * (2 * z5 * C5lo + z5 ^ 2 * V5up)
  else if idx < 76 then 0
  else if idx ≤ 96 then
    let wMin := rowWMinReal bp
    let C0 := 1 / Real.sqrt (1 - Bhi ^ 2 / wMin)
    let (s, cap) :=
      if idx ≤ 82 then (tsReal (idx - 76), C0)
      else if idx ≤ 89 then (tsReal (idx - 83), kappa * (C0 / 2 - 1 / 8))
      else
        let δbar2 := Bhi ^ 2 / wMin
        let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar2))
        (tsReal (idx - 90), kappa * (C0 / 2 - steinBootI M δbar2 / 3))
    let A := (3 / 2 : ℝ) * s - kappa
    let D := A - cap
    A * y ^ 2 + D * (Blo + Bhi) * d
  else if idx < 99 then 0
  else if idx ≤ 102 then
    let e := rhcExpReal bp
    if idx = 99 then
      let m := secLinSlope Blo Bhi (-(((1 - Blo) / 2) ^ e)) (-(((1 - Bhi) / 2) ^ e));
      -(Real.sqrt ((1 - b + a) / 2) + Real.sqrt ((1 - b - a) / 2)) / 2 - m * d
    else if idx = 100 then
      let m := secLinSlope Blo Bhi (-(Blo ^ e)) (-(Bhi ^ e));
      -Real.sqrt b - m * d
    else if idx = 101 then
      let m := secLinSlope Blo Bhi (-((1 - Blo) ^ e)) (-((1 - Bhi) ^ e));
      -Real.sqrt (1 - b) - m * d
    else
      let m := secLinSlope Blo Bhi (-(((1 + Blo) / 2) ^ e)) (-(((1 + Bhi) / 2) ^ e));
      -(Real.sqrt ((1 + b + a) / 2) + Real.sqrt ((1 + b - a) / 2)) / 2 - m * d
  else if idx ≤ 106 then
    let k := hcCompK (idx - 103)
    let e := hcExpReal bp k
    let m := secLinSlope Blo Bhi ((1 - Blo) ^ e) ((1 - Bhi) ^ e)
    (1 - b) ^ k - m * d
  else if idx ≤ 110 then
    let k := hcCompK (idx - 107)
    let e := hcExpReal bp k
    let m := secLinSlope Blo Bhi (((1 + Blo) / 2) ^ e) (((1 + Bhi) / 2) ^ e)
    (((1 + b + a) / 2) ^ k + ((1 + b - a) / 2) ^ k) / 2 - m * d
  else if idx ≤ 114 then
    let k := hcFullK (idx - 111)
    let r0 := ratReal bp.r0
    let f1 := (1 + a + r0 * b) / 2
    let f2 := (1 + a - r0 * b) / 2
    (f1 ^ k + (1 - f1) ^ k + f2 ^ k + (1 - f2) ^ k) / 4
  else 0

/-- Exact real RHS `RHS_idx(r)` for every active Base97 / HC / RHC row `idx ∈ 0..114`. -/
noncomputable def rowRhsReal (bp : BoxParams) (idx : ℕ) (r : ℝ) : ℝ :=
  let Blo := ratReal bp.bLo; let Bhi := ratReal bp.bHi
  let Vlo := ratReal bp.vLo; let Vhi := ratReal bp.vHi
  let Bm := (Blo + Bhi) / 2; let Vm := (Vlo + Vhi) / 2
  if idx = 0 then Bhi
  else if idx = 1 then -Blo
  else if idx = 2 then Vhi
  else if idx = 3 then -Vlo
  else if idx = 4 then 1
  else if idx = 5 then 29 / 32 + Bm ^ 2
  else if idx = 6 then -(2 / 5 : ℝ) - Blo * Bhi
  else if idx ≤ 10 then
    let (B0, V0, sig) := mcCormickReal bp idx
    sig * ((1 - r ^ 2) * (B0 * V0))
  else if idx = 11 then r ^ 4
  else if idx ≤ 15 then 0
  else if idx = 16 then r ^ 4
  else if idx ≤ 21 then secInt Vlo Vhi (idx - 15)
  else if idx = 22 then 3 * Vm ^ 2
  else if idx = 23 then Vm ^ 2
  else if idx = 24 then 2 * secInt Vlo Vhi 3
  else if idx = 25 then 4 * Vm ^ 3 + (8 / 5 : ℝ) * Bhi ^ 2 * secInt Vlo Vhi 2
  else if idx ≤ 37 then 0
  else if idx < 40 then 0
  else if idx ≤ 49 then
    let off := idx - 40
    let k := hc40K (off / 2)
    let e := hcExpReal bp k
    if off % 2 = 0 then secLinInt Blo Bhi (((1 - Blo) / 2) ^ e) (((1 - Bhi) / 2) ^ e)
    else secLinInt Blo Bhi (Blo ^ e) (Bhi ^ e)
  else if idx = 50 then
    let k := r ^ 3 * (1 - r ^ 2)
    k * (secInt Vlo Vhi 3 + (1 / 15 : ℝ) * eaReal bp)
  else if idx = 51 then
    let k := r ^ 3 * (1 - r ^ 2)
    k * (2 * Vm ^ 3 + (1 / 15 : ℝ) * eaReal bp)
  else if idx = 52 then
    let k2 := r ^ 2 * (1 - r ^ 2)
    let ha := (1 - r ^ 2) * (1 + 3 * r ^ 2)
    (1 / 3 : ℝ) * (6 * k2 * Bhi * secInt Vlo Vhi 2 + k2 * ebReal bp + ha * ebetaReal bp)
  else if idx = 53 then
    let k2 := r ^ 2 * (1 - r ^ 2)
    let ha := (1 - r ^ 2) * (1 + 3 * r ^ 2)
    (1 / 3 : ℝ) * (6 * k2 * Blo * Vm ^ 2 + k2 * ebReal bp + ha * ebetaReal bp)
  else if idx = 54 then 2 * Vm ^ 3 + 2 * Bhi ^ 2 * secInt Vlo Vhi 2
  else if idx ≤ 57 then
    let j := idx - 51
    let cj : ℝ := (j.choose 2 : ℝ)
    ((j : ℝ) - 1) * Vm ^ j + cj * Bhi ^ 2 * secInt Vlo Vhi (j - 1)
  else if idx ≤ 66 then 0
  else if idx < 76 then 0
  else if idx ≤ 96 then
    let wMin := rowWMinReal bp
    let C0 := 1 / Real.sqrt (1 - Bhi ^ 2 / wMin)
    let (s, cap) :=
      if idx ≤ 82 then (tsReal (idx - 76), C0)
      else if idx ≤ 89 then (tsReal (idx - 83), kappa * (C0 / 2 - 1 / 8))
      else
        let δbar2 := Bhi ^ 2 / wMin
        let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar2))
        (tsReal (idx - 90), kappa * (C0 / 2 - steinBootI M δbar2 / 3))
    let A := (3 / 2 : ℝ) * s - kappa
    let D := A - cap
    s ^ 3 / 2 + max (D * (Blo * Bhi)) (D * Bm ^ 2)
  else if idx < 99 then 0
  else if idx ≤ 102 then
    let e := rhcExpReal bp
    if idx = 99 then secLinInt Blo Bhi (-(((1 - Blo) / 2) ^ e)) (-(((1 - Bhi) / 2) ^ e))
    else if idx = 100 then secLinInt Blo Bhi (-(Blo ^ e)) (-(Bhi ^ e))
    else if idx = 101 then secLinInt Blo Bhi (-((1 - Blo) ^ e)) (-((1 - Bhi) ^ e))
    else secLinInt Blo Bhi (-(((1 + Blo) / 2) ^ e)) (-(((1 + Bhi) / 2) ^ e))
  else if idx ≤ 106 then
    let k := hcCompK (idx - 103)
    let e := hcExpReal bp k
    secLinInt Blo Bhi ((1 - Blo) ^ e) ((1 - Bhi) ^ e)
  else if idx ≤ 110 then
    let k := hcCompK (idx - 107)
    let e := hcExpReal bp k
    secLinInt Blo Bhi (((1 + Blo) / 2) ^ e) (((1 + Bhi) / 2) ^ e)
  else if idx ≤ 114 then
    let k := hcFullK (idx - 111)
    (1 / 2 : ℝ) ^ hcExpReal bp k
  else 0

/-- Every active row polynomial is reflection-invariant under `(c, a, y) ↦ (-c, -a, -y)`! -/
theorem rowPolyReal_reflect (bp : BoxParams) (idx : ℕ) (r c d a b y : ℝ) :
    rowPolyReal bp idx r (-c) d (-a) b (-y) = rowPolyReal bp idx r c d a b y := by
  have h1m : (1 - b + -a) / 2 = (1 - b - a) / 2 := by ring
  have h2m : (1 - b - -a) / 2 = (1 - b + a) / 2 := by ring
  have h1p : (1 + b + -a) / 2 = (1 + b - a) / 2 := by ring
  have h2p : (1 + b - -a) / 2 = (1 + b + a) / 2 := by ring
  unfold rowPolyReal
  by_cases h16 : idx ≤ 16
  · interval_cases idx <;> simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] <;>
      (try rcases mcCormickReal bp _ with ⟨B0, V0, sig⟩; dsimp only) <;> ring
  have hne16 : ∀ m, m ≤ 16 → ¬(idx = m) := fun m hm => by omega
  have hle16 : ∀ m, m ≤ 16 → ¬(idx ≤ m) := fun m hm => by omega
  simp only [hne16 0 (by omega), hne16 1 (by omega), hne16 2 (by omega), hne16 3 (by omega),
    hne16 4 (by omega), hne16 5 (by omega), hne16 6 (by omega), hle16 10 (by omega),
    hne16 11 (by omega), hne16 12 (by omega), hne16 13 (by omega), hne16 14 (by omega),
    hne16 15 (by omega), hne16 16 (by omega), ↓reduceIte]
  by_cases h37 : idx ≤ 37
  · by_cases h21 : idx ≤ 21
    · simp only [h21, ↓reduceIte]; rw [pow_mul, neg_sq, ← pow_mul]
    by_cases h22 : idx = 22
    · subst h22; simp only [Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h23 : idx = 23
    · subst h23; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h24 : idx = 24
    · subst h24; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h25 : idx = 25
    · subst h25; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h33 : idx ≤ 33
    · simp only [h21, h22, h23, h24, h25, h33, ↓reduceIte]
      rcases coupledDY2Real bp idx with ⟨z, B0, V0⟩; dsimp only; ring
    · simp only [h21, h22, h23, h24, h25, h33, h37, ↓reduceIte]; ring
  have hne37 : ∀ m, m ≤ 37 → ¬(idx = m) := fun m hm => by omega
  have hle37 : ∀ m, m ≤ 37 → ¬(idx ≤ m) := fun m hm => by omega
  simp only [hle37 21 (by omega), hne37 22 (by omega), hne37 23 (by omega), hne37 24 (by omega),
    hne37 25 (by omega), hle37 33 (by omega), hle37 37 (by omega), ↓reduceIte]
  by_cases hlt40 : idx < 40
  · simp only [hlt40, ↓reduceIte]
  simp only [hlt40, ↓reduceIte]
  by_cases h66 : idx ≤ 66
  · by_cases h49 : idx ≤ 49
    · simp only [h49, ↓reduceIte]
      split_ifs
      · rw [h1m, h2m]; ring
      · rfl
    by_cases h50 : idx = 50
    · subst h50; simp only [Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h51 : idx = 51
    · subst h51; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h52 : idx = 52
    · subst h52; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h53 : idx = 53
    · subst h53; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h54 : idx = 54
    · subst h54; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; ring
    by_cases h57 : idx ≤ 57
    · simp only [h49, h50, h51, h52, h53, h54, h57, ↓reduceIte]; rw [pow_mul, neg_sq, ← pow_mul]
    · simp only [h49, h50, h51, h52, h53, h54, h57, h66, ↓reduceIte]
      rcases chaosZ3Z5Real idx with ⟨z3, z5⟩; dsimp only; ring
  have hne66 : ∀ m, m ≤ 66 → ¬(idx = m) := fun m hm => by omega
  have hle66 : ∀ m, m ≤ 66 → ¬(idx ≤ m) := fun m hm => by omega
  simp only [hle66 49 (by omega), hne66 50 (by omega), hne66 51 (by omega), hne66 52 (by omega),
    hne66 53 (by omega), hne66 54 (by omega), hle66 57 (by omega), hle66 66 (by omega), ↓reduceIte]
  by_cases hlt76 : idx < 76
  · simp only [hlt76, ↓reduceIte]
  simp only [hlt76, ↓reduceIte]
  by_cases h96 : idx ≤ 96
  · simp only [h96, ↓reduceIte]; ring
  simp only [h96, ↓reduceIte]
  by_cases hlt99 : idx < 99
  · simp only [hlt99, ↓reduceIte]
  simp only [hlt99, ↓reduceIte]
  by_cases h102 : idx ≤ 102
  · simp only [h102, ↓reduceIte]
    split_ifs
    · rw [h1m, h2m]; ring
    · rfl
    · rfl
    · rw [h1p, h2p]; ring
  simp only [h102, ↓reduceIte]
  by_cases h106 : idx ≤ 106
  · simp only [h106, ↓reduceIte]
  simp only [h106, ↓reduceIte]
  by_cases h110 : idx ≤ 110
  · simp only [h110, ↓reduceIte]; rw [h1p, h2p]; ring
  simp only [h110, ↓reduceIte]
  by_cases h114 : idx ≤ 114
  · simp only [h114, ↓reduceIte]
    have h1 : (1 + -a + ratReal bp.r0 * b) / 2 = 1 - (1 + a - ratReal bp.r0 * b) / 2 := by ring
    have h3 : (1 + -a - ratReal bp.r0 * b) / 2 = 1 - (1 + a + ratReal bp.r0 * b) / 2 := by ring
    rw [h1, h3, sub_sub_cancel, sub_sub_cancel]; ring
  · simp only [h114, ↓reduceIte]

/-! ## 2. Row-Allowance Unpacking & Expectation Soundness by Index Block -/

/-- Helper: unpack `isRowAllowed bp idx = true` into index bounds and `W₁` flags. -/
lemma isRowAllowed_spec {bp : BoxParams} {idx : ℕ} (h : isRowAllowed bp idx = true) :
    idx ≤ 114 ∧
    (idx ≠ 38 ∧ idx ≠ 39 ∧ ¬(67 ≤ idx ∧ idx ≤ 75) ∧ idx ≠ 97 ∧ idx ≠ 98) ∧
    (idx = 5 → bp.allowW1Range = true) ∧
    ((idx = 6 ∨ (76 ≤ idx ∧ idx ≤ 96)) → bp.allowW1Ge25 = true) := by
  unfold isRowAllowed isActiveBase97Row isBannedRow at h
  obtain ⟨hact, hflag⟩ := band_eq_true_iff.mp h
  obtain ⟨hle, hnb⟩ := band_eq_true_iff.mp hact
  obtain ⟨hnb1, hn98⟩ := band_eq_true_iff.mp hnb
  have hle' : idx ≤ 114 := Nat.ble_eq.mp hle
  have hban_f := (bnot_eq_true _).mp hnb1
  have hn98' : idx ≠ 98 := by
    have hf := (bnot_eq_true _).mp hn98
    intro heq; subst heq; cases hf
  have hban : idx ≠ 38 ∧ idx ≠ 39 ∧ ¬(67 ≤ idx ∧ idx ≤ 75) ∧ idx ≠ 97 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq; subst heq; cases hban_f
    · intro heq; subst heq; cases hban_f
    · rintro ⟨h67, h75⟩
      have hb1 : Nat.ble 67 idx = true := Nat.ble_eq.mpr h67
      have hb2 : Nat.ble idx 75 = true := Nat.ble_eq.mpr h75
      have htrue : bor (Nat.beq idx 38) (bor (Nat.beq idx 39)
        (bor (band (Nat.ble 67 idx) (Nat.ble idx 75)) (Nat.beq idx 97))) = true :=
        bor_eq_true_iff.mpr (Or.inr (bor_eq_true_iff.mpr (Or.inr
          (bor_eq_true_iff.mpr (Or.inl (band_eq_true_iff.mpr ⟨hb1, hb2⟩))))))
      rw [htrue] at hban_f; cases hban_f
    · intro heq; subst heq; cases hban_f
  refine ⟨hle', ⟨hban.1, hban.2.1, hban.2.2.1, hban.2.2.2, hn98'⟩, ?_, ?_⟩
  · intro heq; subst heq; simpa [bsel_true] using hflag
  · intro h6; rcases h6 with rfl | ⟨h76, h96⟩
    · have h5f : Nat.beq 6 5 = false := rfl
      have h6t : bor (Nat.beq 6 6) (band (Nat.ble 76 6) (Nat.ble 6 96)) = true :=
        bor_eq_true_iff.mpr (Or.inl rfl)
      rw [h5f, bsel_false, h6t, bsel_true] at hflag; exact hflag
    · have hn5 : Nat.beq idx 5 = false := by cases h5 : Nat.beq idx 5 <;> [rfl; (have := Nat.eq_of_beq_eq_true h5; omega)]
      have h76b : Nat.ble 76 idx = true := Nat.ble_eq.mpr h76
      have h96b : Nat.ble idx 96 = true := Nat.ble_eq.mpr h96
      have horT : bor (Nat.beq idx 6) (band (Nat.ble 76 idx) (Nat.ble idx 96)) = true :=
        bor_eq_true_iff.mpr (Or.inr (band_eq_true_iff.mpr ⟨h76b, h96b⟩))
      rw [hn5, bsel_false, horT, bsel_true] at hflag; exact hflag

/-- Helper: `row111_114_hc_f` extended to include `r₀ = 0` as well as `0 < r₀`. -/
private lemma row111_114_hc_f_any {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)
    {k : ℕ} (hk : 2 ≤ k) {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1) :
    let f1 : (ι → Bool) → ℝ := fun x => (1 + S.a r x + r₀ * S.b r x) / 2
    let f2 : (ι → Bool) → ℝ := fun x => (1 + S.a r x - r₀ * S.b r x) / 2
    E (fun x => (f1 x ^ k + (1 - f1 x) ^ k + f2 x ^ k + (1 - f2 x) ^ k) / 4) ≤
      (1 / 2 : ℝ) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) := by
  rcases eq_or_lt_of_le (hr0.trans hrr₀) with hr0_eq | hr0_pos
  · have hr_zero : r = 0 := by linarith
    have hr₀_zero : r₀ = 0 := hr0_eq.symm
    subst hr_zero hr₀_zero
    intro f1 f2
    have ha0 : ∀ x, S.a 0 x = 0 := fun x => by
      unfold SectionLaw.a
      rw [T_eq_sum_fc]
      have honly : ∀ T' : Finset ι, T' ≠ ∅ → (0 : ℝ) ^ T'.card * fc S.c T' * chi T' x = 0 := fun T' hT' => by
        rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hT'))]; ring
      rw [Finset.sum_eq_single ∅ (fun T' _ hT' => honly T' hT') (by simp)]
      simp [fc_empty, chi_empty, S.hc_bal]
    have hfun : (fun x => (f1 x ^ k + (1 - f1 x) ^ k + f2 x ^ k + (1 - f2 x) ^ k) / 4) =
        fun _ => (1 / 2 : ℝ) ^ k := by
      funext x; dsimp [f1, f2]; rw [ha0 x]; ring
    rw [hfun, E_const]
    have hexp : (k : ℝ) / (1 + ((k : ℝ) - 1) * (0 : ℝ) ^ 2) = (k : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  · exact Rows.row111_114_hc_f S hk hr0 hrr₀ hr0_pos hr₀1

/-- Helper for Rows 76–96: `max (D * (B_lo * B_hi)) (D * Bm²) = if D < 0 then D * B_lo * B_hi else D * Bm²`. -/
private lemma max_prod_bm2_eq (Blo Bhi D : ℝ) :
    max (D * (Blo * Bhi)) (D * ((Blo + Bhi) / 2) ^ 2) =
      if D < 0 then D * Blo * Bhi else D * ((Blo + Bhi) / 2) ^ 2 := by
  have hle : Blo * Bhi ≤ ((Blo + Bhi) / 2) ^ 2 := by nlinarith [sq_nonneg (Bhi - Blo)]
  split_ifs with hD
  · have h1 : D * ((Blo + Bhi) / 2) ^ 2 ≤ D * (Blo * Bhi) := by nlinarith
    rw [max_eq_left h1]; ring
  · push Not at hD
    have h1 : D * (Blo * Bhi) ≤ D * ((Blo + Bhi) / 2) ^ 2 := by nlinarith
    exact max_eq_right h1

private lemma E_rowPolyReal_le_0_16 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} {idx : ℕ}
    (hbp : bp.Sound r S.β S.v) (hallow : isRowAllowed bp idx = true) (h16 : idx ≤ 16) :
    E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      rowRhsReal bp idx r := by
  obtain ⟨_, _, hW5, hW6⟩ := isRowAllowed_spec hallow
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hr1 : r ≤ 1 := le_trans hbp.hr_hi (le_trans hord.1.2.2.1 hord.1.2.2.2)
  have hr1sq : r ^ 2 ≤ 1 := by nlinarith
  interval_cases idx <;> unfold rowPolyReal rowRhsReal
  · simp only [↓reduceIte]; exact Rows.row0 S hbp.hb_hi
  · simp only [Nat.one_ne_zero, ↓reduceIte]; exact Rows.row1 S hbp.hb_lo
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]; exact Rows.row2 S hbp.hv_hi
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]; exact Rows.row3 S hbp.hv_lo
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]; exact Rows.row4 S
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]; exact Rows.row5 S (hbp.hW1_hi (hW5 rfl))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    exact Rows.row6 S hbp.hb_lo hbp.hb_hi (hbp.hW1_lo (hW6 (Or.inl rfl)))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, mcCormickReal, one_mul]
    rw [← mul_assoc]
    exact Rows.row7_8 S hr1sq (mul_nonneg (sub_nonneg.mpr hbp.hb_lo) (sub_nonneg.mpr hbp.hv_lo))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, mcCormickReal, one_mul]
    rw [← mul_assoc]
    exact Rows.row7_8 S hr1sq (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbp.hb_hi) (sub_nonpos.mpr hbp.hv_hi))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, mcCormickReal]
    have h := Rows.row9_10 S hr1sq (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbp.hb_lo) (sub_nonpos.mpr hbp.hv_hi))
    rw [show (fun z => (-1 : ℝ) * (-(S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 + (1 - r ^ 2) * (ratReal bp.bLo * S.Y z ^ 2 + ratReal bp.vHi * S.d z))) =
        fun z => (S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 - (1 - r ^ 2) * (ratReal bp.bLo * S.Y z ^ 2 + ratReal bp.vHi * S.d z)
        from funext fun z => by ring,
      show (-1 : ℝ) * ((1 - r ^ 2) * (ratReal bp.bLo * ratReal bp.vHi)) = -((1 - r ^ 2) * ratReal bp.bLo * ratReal bp.vHi) by ring]
    exact h
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, mcCormickReal]
    have h := Rows.row9_10 S hr1sq (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbp.hb_hi) (sub_nonneg.mpr hbp.hv_lo))
    rw [show (fun z => (-1 : ℝ) * (-(S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 + (1 - r ^ 2) * (ratReal bp.bHi * S.Y z ^ 2 + ratReal bp.vLo * S.d z))) =
        fun z => (S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 - (1 - r ^ 2) * (ratReal bp.bHi * S.Y z ^ 2 + ratReal bp.vLo * S.d z)
        from funext fun z => by ring,
      show (-1 : ℝ) * ((1 - r ^ 2) * (ratReal bp.bHi * ratReal bp.vLo)) = -((1 - r ^ 2) * ratReal bp.bHi * ratReal bp.vLo) by ring]
    exact h
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; exact Rows.row11 S hr0 hr1
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; exact Rows.row12 S hr0 hr1
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    exact Rows.row13 S hr0 hr1 hbp.hb_lo hbp.hb_hi
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    rw [E_smul]; exact Rows.row14 S hr0 hr1 hbp.hb_lo hbp.hb_hi
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    exact Rows.row15 S hr0 hr1 hbp.hb_lo hbp.hb_hi
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    exact Rows.row16 S hr0 hr1 hbp.hb_lo hbp.hb_hi

private lemma E_rowPolyReal_le_17_37 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} {idx : ℕ}
    (hbp : bp.Sound r S.β S.v) (h17 : 17 ≤ idx) (h37 : idx ≤ 37) :
    E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      rowRhsReal bp idx r := by
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hr1 : r ≤ 1 := le_trans hbp.hr_hi (le_trans hord.1.2.2.1 hord.1.2.2.2)
  have hB0 : 0 ≤ ratReal bp.bLo := hord.2.1.1
  have hV0 : 0 ≤ ratReal bp.vLo := hord.2.2.1.1
  have hne : ∀ m, m ≤ 16 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m ≤ 16 → ¬(idx ≤ m) := fun m hm => by omega
  unfold rowPolyReal rowRhsReal
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hle 10 (by omega),
    hne 11 (by omega), hne 12 (by omega), hne 13 (by omega), hne 14 (by omega),
    hne 15 (by omega), hle 15 (by omega), hne 16 (by omega), ↓reduceIte]
  by_cases h21 : idx ≤ 21
  · simp only [h21, ↓reduceIte]; exact Rows.row17_21 S hV0 hbp.hv_lo hbp.hv_hi (by omega)
  by_cases h22 : idx = 22
  · subst h22; simp only [Nat.reduceLeDiff, ↓reduceIte]; exact Rows.row22 S hbp.hb_hi
  by_cases h23 : idx = 23
  · subst h23; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; exact Rows.row23 S
  by_cases h24 : idx = 24
  · subst h24; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    rw [E_smul]; exact Rows.row24 S hV0 hbp.hv_lo hbp.hv_hi
  by_cases h25 : idx = 25
  · subst h25; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    rw [E_smul]; exact Rows.row25 S hB0 hbp.hb_lo hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi
  by_cases h33 : idx ≤ 33
  · have hge26 : 26 ≤ idx := by omega
    interval_cases idx <;>
    · simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, coupledDY2Real]
      exact Rows.row26_33 S hr0 hr1 hbp.hb_lo hbp.hb_hi (by nlinarith [hbp.hb_lo, hbp.hb_hi, hbp.hv_lo, hbp.hv_hi])
  · simp only [h21, h22, h23, h24, h25, h33, h37, ↓reduceIte]
    exact Rows.row34_37 S hr0 hr1 hV0 hbp.hv_lo hbp.hv_hi

private lemma E_rowPolyReal_le_40_66 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} {idx : ℕ}
    (hbp : bp.Sound r S.β S.v) (h40 : 40 ≤ idx) (h66 : idx ≤ 66) :
    E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      rowRhsReal bp idx r := by
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0 : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  have hr1 : r ≤ 1 := le_trans hrr0 hord.1.2.2.2
  have hB0 : 0 ≤ ratReal bp.bLo := hord.2.1.1
  have hB1 : ratReal bp.bHi ≤ 1 := hord.2.1.2.2
  have hV0 : 0 ≤ ratReal bp.vLo := hord.2.2.1.1
  have hne : ∀ m, m < 40 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 40 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt40 : ¬(idx < 40) := by omega
  unfold rowPolyReal rowRhsReal
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hle 10 (by omega),
    hne 11 (by omega), hne 12 (by omega), hne 13 (by omega), hne 14 (by omega),
    hne 15 (by omega), hle 15 (by omega), hne 16 (by omega), hle 21 (by omega),
    hne 22 (by omega), hne 23 (by omega), hne 24 (by omega), hne 25 (by omega),
    hle 33 (by omega), hle 37 (by omega), hlt40, ↓reduceIte]
  by_cases h49 : idx ≤ 49
  · simp only [h49, ↓reduceIte]
    have hk2 : 2 ≤ hc40K ((idx - 40) / 2) := by
      have : (idx - 40) / 2 ≤ 4 := by omega
      interval_cases ((idx - 40) / 2) <;> simp [hc40K]
    split_ifs
    · have h := Rows.row_hc_u S hk2 hr0 hrr0 hord.1.2.2.2 hbp.hb_lo hbp.hb_hi hB1 le_rfl le_rfl
      dsimp only [SectionLaw.u1, SectionLaw.u2] at h
      unfold secLinSlope secLinInt hcExpReal; split_ifs at h ⊢ <;> exact h
    · have h := Rows.row_hc_b S hk2 hr0 hrr0 hord.1.2.2.2 hB0 hbp.hb_lo hbp.hb_hi le_rfl le_rfl
      dsimp only at h
      unfold secLinSlope secLinInt hcExpReal; split_ifs at h ⊢ <;> exact h
  by_cases h50 : idx = 50
  · subst h50; simp only [Nat.reduceLeDiff, ↓reduceIte]
    rw [E_smul]; exact (Rows.row50_51 S hr0 hr1 hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi (le_refl (cap3Real bp))).1
  by_cases h51 : idx = 51
  · subst h51; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    rw [E_smul]; exact (Rows.row50_51 S hr0 hr1 hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi (le_refl (cap3Real bp))).2
  by_cases h52 : idx = 52
  · subst h52; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    rw [E_smul]; exact (Rows.row52_53 S hr0 hr1 hB0 hbp.hb_lo hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi (le_refl (d2capReal bp))).1
  by_cases h53 : idx = 53
  · subst h53; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    rw [E_smul]; exact (Rows.row52_53 S hr0 hr1 hB0 hbp.hb_lo hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi (le_refl (d2capReal bp))).2
  by_cases h54 : idx = 54
  · subst h54; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    exact Rows.row54 S hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi
  by_cases h57 : idx ≤ 57
  · simp only [h49, h50, h51, h52, h53, h54, h57, ↓reduceIte]
    exact Rows.row55_57 S hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi (by omega)
  · simp only [h49, h50, h51, h52, h53, h54, h57, h66, ↓reduceIte]
    have hz5 : (chaosZ3Z5Real idx).2 ≤ 0 := by
      unfold chaosZ3Z5Real; dsimp only
      have : (idx - 58) % 3 < 3 := Nat.mod_lt _ (by omega)
      interval_cases ((idx - 58) % 3) <;> norm_num
    exact Rows.row58_66 S hr0 hr1 hz5 hbp.hb_hi hV0 hbp.hv_lo hbp.hv_hi (le_refl (cap3Real bp))

private lemma E_rowPolyReal_le_76_96 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} {idx : ℕ}
    (hbp : bp.Sound r S.β S.v) (hallow : isRowAllowed bp idx = true)
    (h76 : 76 ≤ idx) (h96 : idx ≤ 96)
    (hdom : ratReal bp.bHi ^ 2 < rowWMinReal bp) :
    E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      rowRhsReal bp idx r := by
  obtain ⟨_, _, _, hW6⟩ := isRowAllowed_spec hallow
  have hord := BoxParams.valid_order hbp.valid
  have hB0 : 0 ≤ ratReal bp.bLo := hord.2.1.1
  have hW1 := hbp.hW1_lo (hW6 (Or.inr ⟨h76, h96⟩))
  have hne : ∀ m, m < 76 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 76 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 76 → ¬(idx < m) := fun m hm => by omega
  unfold rowPolyReal rowRhsReal
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hle 10 (by omega),
    hne 11 (by omega), hne 12 (by omega), hne 13 (by omega), hne 14 (by omega),
    hne 15 (by omega), hle 15 (by omega), hne 16 (by omega), hle 21 (by omega),
    hne 22 (by omega), hne 23 (by omega), hne 24 (by omega), hne 25 (by omega),
    hle 33 (by omega), hle 37 (by omega), hlt 40 (by omega), hle 49 (by omega),
    hne 50 (by omega), hne 51 (by omega), hne 52 (by omega), hne 53 (by omega),
    hne 54 (by omega), hle 57 (by omega), hle 66 (by omega), hlt 76 (by omega), h96, ↓reduceIte]
  have hrew : ∀ (A D : ℝ), (fun z => A * S.Y z ^ 2 + D * (ratReal bp.bLo + ratReal bp.bHi) * S.d z) =
      fun z => A * S.Y z ^ 2 + D * (2 * ((ratReal bp.bLo + ratReal bp.bHi) / 2)) * S.d z :=
    fun A D => funext fun z => by ring
  unfold rowWMinReal at hdom ⊢
  by_cases h82 : idx ≤ 82
  · simp only [h82, ↓reduceIte, max_prod_bm2_eq]
    have h := Rows.row76_82 S (tsReal_nonneg (idx - 76)) hB0 hbp.hb_lo hbp.hb_hi hbp.hv_lo hW1 hdom le_rfl
    dsimp only at h ⊢
    split_ifs at h ⊢
    · exact h
    · rw [hrew]; exact h
  · by_cases h89 : idx ≤ 89
    · simp only [h82, h89, ↓reduceIte, max_prod_bm2_eq]
      have h := Rows.row83_89 S (tsReal_nonneg (idx - 83)) hB0 hbp.hb_lo hbp.hb_hi hbp.hv_lo hW1 hdom le_rfl
      dsimp only at h ⊢
      split_ifs at h ⊢
      · exact h
      · rw [hrew]; exact h
    · simp only [h82, h89, ↓reduceIte, max_prod_bm2_eq]
      have h := Rows.row90_96 S (tsReal_nonneg (idx - 90)) hB0 hbp.hb_lo hbp.hb_hi hbp.hv_lo hW1 hdom le_rfl
      dsimp only at h ⊢
      split_ifs at h ⊢
      · exact h
      · rw [hrew]; exact h

private lemma E_rowPolyReal_le_99_114 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} {idx : ℕ}
    (hbp : bp.Sound r S.β S.v) (h99 : 99 ≤ idx) (h114 : idx ≤ 114) :
    E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      rowRhsReal bp idx r := by
  have hord := BoxParams.valid_order hbp.valid
  have hr0 : 0 ≤ r := le_trans hord.1.1 hbp.hr_lo
  have hrr0 : r ≤ ratReal bp.r0 := le_trans hbp.hr_hi hord.1.2.2.1
  have hB0 : 0 ≤ ratReal bp.bLo := hord.2.1.1
  have hB1 : ratReal bp.bHi ≤ 1 := hord.2.1.2.2
  have hne : ∀ m, m < 99 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 99 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 99 → ¬(idx < m) := fun m hm => by omega
  unfold rowPolyReal rowRhsReal
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hle 10 (by omega),
    hne 11 (by omega), hne 12 (by omega), hne 13 (by omega), hne 14 (by omega),
    hne 15 (by omega), hle 15 (by omega), hne 16 (by omega), hle 21 (by omega),
    hne 22 (by omega), hne 23 (by omega), hne 24 (by omega), hne 25 (by omega),
    hle 33 (by omega), hle 37 (by omega), hlt 40 (by omega), hle 49 (by omega),
    hne 50 (by omega), hne 51 (by omega), hne 52 (by omega), hne 53 (by omega),
    hne 54 (by omega), hle 57 (by omega), hle 66 (by omega), hlt 76 (by omega),
    hle 96 (by omega), hlt 99 (by omega), ↓reduceIte]
  by_cases h102 : idx ≤ 102
  · interval_cases idx
    · simp only [Nat.reduceLeDiff, ↓reduceIte]
      have h := Rows.row99_rhc_u S hr0 hrr0 hord.1.2.2.2 hbp.hb_lo hbp.hb_hi hB1 le_rfl le_rfl
      dsimp only [SectionLaw.u1, SectionLaw.u2] at h
      unfold secLinSlope secLinInt rhcExpReal; split_ifs at h ⊢ <;> exact h
    · simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
      have h := Rows.row100_rhc_b S hr0 hrr0 hord.1.2.2.2 hB0 hbp.hb_lo hbp.hb_hi le_rfl le_rfl
      dsimp only at h
      unfold secLinSlope secLinInt rhcExpReal; split_ifs at h ⊢ <;> exact h
    · simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
      have h := Rows.row101_rhc_ob S hr0 hrr0 hord.1.2.2.2 hbp.hb_lo hbp.hb_hi hB1 le_rfl le_rfl
      dsimp only at h
      unfold secLinSlope secLinInt rhcExpReal; split_ifs at h ⊢ <;> exact h
    · simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
      have h := Rows.row102_rhc_v S hr0 hrr0 hord.1.2.2.2 hB0 hbp.hb_lo hbp.hb_hi le_rfl le_rfl
      dsimp only [SectionLaw.v1, SectionLaw.v2] at h
      unfold secLinSlope secLinInt rhcExpReal; split_ifs at h ⊢ <;> exact h
  by_cases h106 : idx ≤ 106
  · simp only [h102, h106, ↓reduceIte]
    have hk2 : 2 ≤ hcCompK (idx - 103) := by
      have : idx - 103 ≤ 3 := by omega
      interval_cases (idx - 103) <;> simp [hcCompK]
    have h := Rows.row103_106_hc_ob S hk2 hr0 hrr0 hord.1.2.2.2 hbp.hb_lo hbp.hb_hi hB1 le_rfl le_rfl
    dsimp only at h
    unfold secLinSlope secLinInt hcExpReal; split_ifs at h ⊢ <;> exact h
  by_cases h110 : idx ≤ 110
  · simp only [h102, h106, h110, ↓reduceIte]
    have hk2 : 2 ≤ hcCompK (idx - 107) := by
      have : idx - 107 ≤ 3 := by omega
      interval_cases (idx - 107) <;> simp [hcCompK]
    have h := Rows.row107_110_hc_v S hk2 hr0 hrr0 hord.1.2.2.2 hB0 hbp.hb_lo hbp.hb_hi le_rfl le_rfl
    dsimp only [SectionLaw.v1, SectionLaw.v2] at h
    unfold secLinSlope secLinInt hcExpReal; split_ifs at h ⊢ <;> exact h
  · simp only [h102, h106, h110, h114, ↓reduceIte]
    have hk2 : 2 ≤ hcFullK (idx - 111) := by
      have : idx - 111 ≤ 3 := by omega
      interval_cases (idx - 111) <;> simp [hcFullK]
    exact row111_114_hc_f_any S hk2 hr0 hrr0 hord.1.2.2.2

/-- **Master Expectation Soundness for ALL 102 Active Base97 / HC / RHC Rows (`0..114`)**:
directly dispatches every allowed row to its proved theorem in `YuQ9.Base97.{CoreRows,Rows}`! -/
theorem E_rowPolyReal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} {idx : ℕ}
    (hbp : bp.Sound r S.β S.v) (hallow : isRowAllowed bp idx = true)
    (hdom76 : 76 ≤ idx → idx ≤ 96 → ratReal bp.bHi ^ 2 < rowWMinReal bp) :
    E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      rowRhsReal bp idx r := by
  obtain ⟨hle114, ⟨hn38, hn39, hn6775, hn97, hn98⟩, _, _⟩ := isRowAllowed_spec hallow
  by_cases h16 : idx ≤ 16
  · exact E_rowPolyReal_le_0_16 S hbp hallow h16
  by_cases h37 : idx ≤ 37
  · exact E_rowPolyReal_le_17_37 S hbp (by omega) h37
  by_cases h66 : idx ≤ 66
  · exact E_rowPolyReal_le_40_66 S hbp (by omega) h66
  by_cases h96 : idx ≤ 96
  · exact E_rowPolyReal_le_76_96 S hbp hallow (by omega) h96 (hdom76 (by omega) h96)
  · exact E_rowPolyReal_le_99_114 S hbp (by omega) hle114

end YuQ9.Cert.Base97Sound


