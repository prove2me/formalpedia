-- Prove2me | Definitions.hex_47.hex_25.Def_YuQ9_Exterior_Claim3Sound
-- name    : YuQ9_Exterior_Claim3Sound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:56:02.841628+00:00
-- url     : https://prove2.me/theorems/4725b0b6-0479-5a2b-9ec5-09b9c25e2eb3
-- title:
--   YuQ9.Exterior.Claim3Sound: verbatim lift of upstream YuQ9/Exterior/Claim3Sound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Exterior/Claim3Sound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 11 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
import Definitions.hex_95.hex_0f.Def_YuQ9_Exterior_Claim3Eval
import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim3Sound`: Real Soundness of `YuQ9.Exterior.Claim3Eval`

Connects the pure-kernel exact integer Bernstein certificates and `Ball96Ext` expectation checks
in `YuQ9.Exterior.Claim3Eval` to exact real inequalities:
1. One-line `ring` proofs of `subLinear8`, `monToBern8`, `monToBern4`, `monToBern7`,
   `dc7Left`, and `dc7Right`.
2. Soundness of `checkSTree7` and `checkNDPoly`, proving the exact pointwise simplex bound
   `H9 r p q ≤ c₀ (p + q) + c₁ (p² + q²) + c₃ (p⁴ + q⁴) + c₆ (p - q)² + c_R (1 - r)(p + q)`
   for all `p, q ≥ 0` with `p + q ≤ 1` and all `r ∈ [rl, rh]`.
3. Real soundness of `checkNDTailExp` and `checkNDExp`.
-/

namespace YuQ9.Exterior

open YuHalf.Cert
open YuQ9.Exterior.Claim3Eval

/-! ## 1. Real Monomial and Bernstein Evaluators -/

/-- Exact excess potential on the simplex `Δ₂ = {p, q ≥ 0 : p + q ≤ 1}`:
`H₉(r, p, q) = (F₉(r(1 - p - q) + (p - q)) + F₉(r(1 - p - q) - (p - q))) / 2 - F₉(r)`. -/
noncomputable def H9 (r p q : ℝ) : ℝ :=
  (YuQ9.Spec.F9 (r * (1 - (p + q)) + (p - q)) +
   YuQ9.Spec.F9 (r * (1 - (p + q)) - (p - q))) / 2 - YuQ9.Spec.F9 r

def evalMon9 (v : Vec9) (x : ℝ) : ℝ :=
  (v.x0 : ℝ) + (v.x1 : ℝ) * x + (v.x2 : ℝ) * x ^ 2 + (v.x3 : ℝ) * x ^ 3 +
  (v.x4 : ℝ) * x ^ 4 + (v.x5 : ℝ) * x ^ 5 + (v.x6 : ℝ) * x ^ 6 +
  (v.x7 : ℝ) * x ^ 7 + (v.x8 : ℝ) * x ^ 8

def evalBern8 (v : Vec9) (t : ℝ) : ℝ :=
  (v.x0 : ℝ) * (1 - t) ^ 8 +
  8 * (v.x1 : ℝ) * t * (1 - t) ^ 7 +
  28 * (v.x2 : ℝ) * t ^ 2 * (1 - t) ^ 6 +
  56 * (v.x3 : ℝ) * t ^ 3 * (1 - t) ^ 5 +
  70 * (v.x4 : ℝ) * t ^ 4 * (1 - t) ^ 4 +
  56 * (v.x5 : ℝ) * t ^ 5 * (1 - t) ^ 3 +
  28 * (v.x6 : ℝ) * t ^ 6 * (1 - t) ^ 2 +
  8 * (v.x7 : ℝ) * t ^ 7 * (1 - t) +
  (v.x8 : ℝ) * t ^ 8

def evalMon5 (v : Vec5) (x : ℝ) : ℝ :=
  (v.x0 : ℝ) + (v.x1 : ℝ) * x + (v.x2 : ℝ) * x ^ 2 + (v.x3 : ℝ) * x ^ 3 + (v.x4 : ℝ) * x ^ 4

def evalBern4 (v : Vec5) (u : ℝ) : ℝ :=
  (v.x0 : ℝ) * (1 - u) ^ 4 +
  4 * (v.x1 : ℝ) * u * (1 - u) ^ 3 +
  6 * (v.x2 : ℝ) * u ^ 2 * (1 - u) ^ 2 +
  4 * (v.x3 : ℝ) * u ^ 3 * (1 - u) +
  (v.x4 : ℝ) * u ^ 4

def evalMon8 (v : Vec8) (x : ℝ) : ℝ :=
  (v.x0 : ℝ) + (v.x1 : ℝ) * x + (v.x2 : ℝ) * x ^ 2 + (v.x3 : ℝ) * x ^ 3 +
  (v.x4 : ℝ) * x ^ 4 + (v.x5 : ℝ) * x ^ 5 + (v.x6 : ℝ) * x ^ 6 + (v.x7 : ℝ) * x ^ 7

def evalBern7 (v : Vec8) (s : ℝ) : ℝ :=
  (v.x0 : ℝ) * (1 - s) ^ 7 +
  7 * (v.x1 : ℝ) * s * (1 - s) ^ 6 +
  21 * (v.x2 : ℝ) * s ^ 2 * (1 - s) ^ 5 +
  35 * (v.x3 : ℝ) * s ^ 3 * (1 - s) ^ 4 +
  35 * (v.x4 : ℝ) * s ^ 4 * (1 - s) ^ 3 +
  21 * (v.x5 : ℝ) * s ^ 5 * (1 - s) ^ 2 +
  7 * (v.x6 : ℝ) * s ^ 6 * (1 - s) +
  (v.x7 : ℝ) * s ^ 7

/-! ## 2. Exact 1D Algebraic Identities (`ring`) -/

private lemma evalMon9_subLinear8 (rl dr d : Int) {hd : (d : ℝ) ≠ 0} (v : Vec9) (t : ℝ) :
    evalMon9 (subLinear8 rl dr d v) t =
      (d : ℝ) ^ 8 * evalMon9 v (((rl : ℝ) + (dr : ℝ) * t) / (d : ℝ)) := by
  unfold subLinear8 evalMon9
  simp only [withInt_eq]
  push_cast
  field_simp [hd]
  ring

private lemma evalBern8_monToBern8 (v : Vec9) (t : ℝ) :
    evalBern8 (monToBern8 v) t = 280 * evalMon9 v t := by
  unfold evalBern8 monToBern8 evalMon9
  push_cast; ring

private lemma evalBern4_monToBern4 (v : Vec5) (u : ℝ) :
    evalBern4 (monToBern4 v) u = 12 * evalMon5 v u := by
  unfold evalBern4 monToBern4 evalMon5
  push_cast; ring

private lemma evalBern7_monToBern7 (v : Vec8) (s : ℝ) :
    evalBern7 (monToBern7 v) s = 105 * evalMon8 v s := by
  unfold evalBern7 monToBern7 evalMon8
  push_cast; ring

private lemma evalBern7_dc7Left (v : Vec8) (y : ℝ) :
    evalBern7 (dc7Left v) y = 128 * evalBern7 v (y / 2) := by
  unfold evalBern7 dc7Left
  push_cast; ring

private lemma evalBern7_dc7Right (v : Vec8) (y : ℝ) :
    evalBern7 (dc7Right v) y = 128 * evalBern7 v ((1 + y) / 2) := by
  unfold evalBern7 dc7Right
  push_cast; ring

/-! ## 3. 1D `STree` Soundness -/

private lemma intNonneg_sound {z : Int} (h : intNonneg z = true) : (0 : ℝ) ≤ (z : ℝ) := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact Nat.cast_nonneg n
  | negSucc n => simp [intNonneg] at h

private lemma allNonneg8_sound {v : Vec8} (h : allNonneg8 v = true)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ evalBern7 v s := by
  unfold allNonneg8 at h
  obtain ⟨h0, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h1, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h2, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h3, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h4, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h5, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h6, h7⟩ := band_eq_true_iff.mp h
  have c0 := intNonneg_sound h0
  have c1 := intNonneg_sound h1
  have c2 := intNonneg_sound h2
  have c3 := intNonneg_sound h3
  have c4 := intNonneg_sound h4
  have c5 := intNonneg_sound h5
  have c6 := intNonneg_sound h6
  have c7 := intNonneg_sound h7
  have h1ms : 0 ≤ 1 - s := by linarith
  unfold evalBern7
  positivity

private lemma checkSTree7_sound :
    ∀ (tr : STree) (v : Vec8), checkSTree7 v tr = true →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ evalBern7 v s := by
  intro tr
  induction tr with
  | leaf =>
    intro v h s hs
    exact allNonneg8_sound h hs.1 hs.2
  | split l r ihl ihr =>
    intro v h s hs
    unfold checkSTree7 at h
    rw [withVec8_eq] at h
    obtain ⟨hl, hr⟩ := band_eq_true_iff.mp h
    rcases le_total s (1 / 2) with hsL | hsR
    · have hy : 2 * s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      have hpos := ihl (dc7Left v) hl (2 * s) hy
      rw [evalBern7_dc7Left, show 2 * s / 2 = s by ring] at hpos
      linarith
    · have hy : 2 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      have hpos := ihr (dc7Right v) hr (2 * s - 1) hy
      rw [evalBern7_dc7Right, show (1 + (2 * s - 1)) / 2 = s by ring] at hpos
      linarith

/-! ## 4. 3D Tensor Soundness and Exact Polynomial Identity -/

/-- Exact real evaluation of the 3D monomial tensor `8000 * pp_bx(s, v, r)`. -/
def evalDualMon3D (bx : NDPolyBox) (s v r : ℝ) : ℝ :=
  let row := fun i j => evalMon9 (dualMonRow bx i j) r
  let plane := fun i =>
    row i 0 + row i 1 * v + row i 2 * v ^ 2 + row i 3 * v ^ 3 + row i 4 * v ^ 4
  plane 0 + plane 1 * s + plane 2 * s ^ 2 + plane 3 * s ^ 3 +
  plane 4 * s ^ 4 + plane 5 * s ^ 5 + plane 6 * s ^ 6 + plane 7 * s ^ 7

private lemma evalBern4_real_eq {p : Plane5x9} {c : Fin 9} {v : ℝ} :
    evalBern4 (stepV p c) v =
      12 * ((p.r0.get c : ℝ) + (p.r1.get c : ℝ) * v + (p.r2.get c : ℝ) * v ^ 2 +
            (p.r3.get c : ℝ) * v ^ 3 + (p.r4.get c : ℝ) * v ^ 4) := by
  unfold stepV
  rw [evalBern4_monToBern4]
  rfl

private lemma checkSliceC_sound {sl : Slice8x5} {tr : STree}
    (hok : checkSliceC sl tr = true) {s v : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ evalBern4 sl.s0 v + evalBern4 sl.s1 v * s + evalBern4 sl.s2 v * s ^ 2 +
        evalBern4 sl.s3 v * s ^ 3 + evalBern4 sl.s4 v * s ^ 4 +
        evalBern4 sl.s5 v * s ^ 5 + evalBern4 sl.s6 v * s ^ 6 +
        evalBern4 sl.s7 v * s ^ 7 := by
  unfold checkSliceC at hok
  rw [withSlice8x5_eq] at hok
  obtain ⟨h0, h⟩ := band_eq_true_iff.mp hok
  obtain ⟨h1, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h2, h⟩ := band_eq_true_iff.mp h
  obtain ⟨h3, h4⟩ := band_eq_true_iff.mp h
  have e0 := checkSTree7_sound tr _ h0 s hs
  have e1 := checkSTree7_sound tr _ h1 s hs
  have e2 := checkSTree7_sound tr _ h2 s hs
  have e3 := checkSTree7_sound tr _ h3 s hs
  have e4 := checkSTree7_sound tr _ h4 s hs
  simp only [stepS, evalBern7_monToBern7] at e0 e1 e2 e3 e4
  have hv0 : 0 ≤ v := hv.1
  have h1mv : 0 ≤ 1 - v := by linarith [hv.2]
  have m0 : 0 ≤ evalMon8 ⟨sl.s0.x0, sl.s1.x0, sl.s2.x0, sl.s3.x0, sl.s4.x0, sl.s5.x0, sl.s6.x0, sl.s7.x0⟩ s := by
    simp only [Vec5.get] at e0; linarith
  have m1 : 0 ≤ evalMon8 ⟨sl.s0.x1, sl.s1.x1, sl.s2.x1, sl.s3.x1, sl.s4.x1, sl.s5.x1, sl.s6.x1, sl.s7.x1⟩ s := by
    simp only [Vec5.get] at e1; linarith
  have m2 : 0 ≤ evalMon8 ⟨sl.s0.x2, sl.s1.x2, sl.s2.x2, sl.s3.x2, sl.s4.x2, sl.s5.x2, sl.s6.x2, sl.s7.x2⟩ s := by
    simp only [Vec5.get] at e2; linarith
  have m3 : 0 ≤ evalMon8 ⟨sl.s0.x3, sl.s1.x3, sl.s2.x3, sl.s3.x3, sl.s4.x3, sl.s5.x3, sl.s6.x3, sl.s7.x3⟩ s := by
    simp only [Vec5.get] at e3; linarith
  have m4 : 0 ≤ evalMon8 ⟨sl.s0.x4, sl.s1.x4, sl.s2.x4, sl.s3.x4, sl.s4.x4, sl.s5.x4, sl.s6.x4, sl.s7.x4⟩ s := by
    simp only [Vec5.get] at e4; linarith
  have hcomb : 0 ≤
      evalMon8 ⟨sl.s0.x0, sl.s1.x0, sl.s2.x0, sl.s3.x0, sl.s4.x0, sl.s5.x0, sl.s6.x0, sl.s7.x0⟩ s * (1 - v) ^ 4 +
      4 * evalMon8 ⟨sl.s0.x1, sl.s1.x1, sl.s2.x1, sl.s3.x1, sl.s4.x1, sl.s5.x1, sl.s6.x1, sl.s7.x1⟩ s * v * (1 - v) ^ 3 +
      6 * evalMon8 ⟨sl.s0.x2, sl.s1.x2, sl.s2.x2, sl.s3.x2, sl.s4.x2, sl.s5.x2, sl.s6.x2, sl.s7.x2⟩ s * v ^ 2 * (1 - v) ^ 2 +
      4 * evalMon8 ⟨sl.s0.x3, sl.s1.x3, sl.s2.x3, sl.s3.x3, sl.s4.x3, sl.s5.x3, sl.s6.x3, sl.s7.x3⟩ s * v ^ 3 * (1 - v) +
      evalMon8 ⟨sl.s0.x4, sl.s1.x4, sl.s2.x4, sl.s3.x4, sl.s4.x4, sl.s5.x4, sl.s6.x4, sl.s7.x4⟩ s * v ^ 4 := by
    positivity
  have hrearr :
      evalMon8 ⟨sl.s0.x0, sl.s1.x0, sl.s2.x0, sl.s3.x0, sl.s4.x0, sl.s5.x0, sl.s6.x0, sl.s7.x0⟩ s * (1 - v) ^ 4 +
      4 * evalMon8 ⟨sl.s0.x1, sl.s1.x1, sl.s2.x1, sl.s3.x1, sl.s4.x1, sl.s5.x1, sl.s6.x1, sl.s7.x1⟩ s * v * (1 - v) ^ 3 +
      6 * evalMon8 ⟨sl.s0.x2, sl.s1.x2, sl.s2.x2, sl.s3.x2, sl.s4.x2, sl.s5.x2, sl.s6.x2, sl.s7.x2⟩ s * v ^ 2 * (1 - v) ^ 2 +
      4 * evalMon8 ⟨sl.s0.x3, sl.s1.x3, sl.s2.x3, sl.s3.x3, sl.s4.x3, sl.s5.x3, sl.s6.x3, sl.s7.x3⟩ s * v ^ 3 * (1 - v) +
      evalMon8 ⟨sl.s0.x4, sl.s1.x4, sl.s2.x4, sl.s3.x4, sl.s4.x4, sl.s5.x4, sl.s6.x4, sl.s7.x4⟩ s * v ^ 4 =
      evalBern4 sl.s0 v + evalBern4 sl.s1 v * s + evalBern4 sl.s2 v * s ^ 2 +
      evalBern4 sl.s3 v * s ^ 3 + evalBern4 sl.s4 v * s ^ 4 +
      evalBern4 sl.s5 v * s ^ 5 + evalBern4 sl.s6 v * s ^ 6 +
      evalBern4 sl.s7 v * s ^ 7 := by
    unfold evalMon8 evalBern4; ring
  linarith

private def planeVal (p : Plane5x9) (v : ℝ) (c : Fin 9) : ℝ :=
  (p.r0.get c : ℝ) + (p.r1.get c : ℝ) * v + (p.r2.get c : ℝ) * v ^ 2 +
  (p.r3.get c : ℝ) * v ^ 3 + (p.r4.get c : ℝ) * v ^ 4

private lemma bern8_plane_sum (p : Plane5x9) (v t : ℝ) :
    planeVal p v ⟨0, by decide⟩ * (1 - t) ^ 8 +
    8 * planeVal p v ⟨1, by decide⟩ * t * (1 - t) ^ 7 +
    28 * planeVal p v ⟨2, by decide⟩ * t ^ 2 * (1 - t) ^ 6 +
    56 * planeVal p v ⟨3, by decide⟩ * t ^ 3 * (1 - t) ^ 5 +
    70 * planeVal p v ⟨4, by decide⟩ * t ^ 4 * (1 - t) ^ 4 +
    56 * planeVal p v ⟨5, by decide⟩ * t ^ 5 * (1 - t) ^ 3 +
    28 * planeVal p v ⟨6, by decide⟩ * t ^ 6 * (1 - t) ^ 2 +
    8 * planeVal p v ⟨7, by decide⟩ * t ^ 7 * (1 - t) +
    planeVal p v ⟨8, by decide⟩ * t ^ 8 =
    evalBern8 p.r0 t + evalBern8 p.r1 t * v + evalBern8 p.r2 t * v ^ 2 +
    evalBern8 p.r3 t * v ^ 3 + evalBern8 p.r4 t * v ^ 4 := by
  unfold planeVal evalBern8 Vec9.get
  ring

private lemma checkNDPoly_eval_nonneg {bx : NDPolyBox}
    (hok : checkNDPoly bx = true) (_hrlh : bx.rlNum ≤ bx.rhNum) (hden : 0 < bx.rDen)
    {s v t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ evalDualMon3D bx s v
      (((bx.rlNum : ℝ) + ((bx.rhNum - bx.rlNum : ℕ) : ℝ) * t) / (bx.rDen : ℝ)) := by
  unfold checkNDPoly at hok
  simp only [withPlane5x9_eq] at hok
  obtain ⟨hc0, hok⟩ := band_eq_true_iff.mp hok
  obtain ⟨hc1, hok⟩ := band_eq_true_iff.mp hok
  obtain ⟨hc2, hok⟩ := band_eq_true_iff.mp hok
  obtain ⟨hc3, hok⟩ := band_eq_true_iff.mp hok
  obtain ⟨hc4, hok⟩ := band_eq_true_iff.mp hok
  obtain ⟨hc5, hok⟩ := band_eq_true_iff.mp hok
  obtain ⟨hc6, hok⟩ := band_eq_true_iff.mp hok
  obtain ⟨hc7, hc8⟩ := band_eq_true_iff.mp hok
  let p0 := buildPlaneT bx 0; let p1 := buildPlaneT bx 1
  let p2 := buildPlaneT bx 2; let p3 := buildPlaneT bx 3
  let p4 := buildPlaneT bx 4; let p5 := buildPlaneT bx 5
  let p6 := buildPlaneT bx 6; let p7 := buildPlaneT bx 7
  let F : Fin 9 → ℝ := fun c =>
    planeVal p0 v c + planeVal p1 v c * s + planeVal p2 v c * s ^ 2 + planeVal p3 v c * s ^ 3 +
    planeVal p4 v c * s ^ 4 + planeVal p5 v c * s ^ 5 + planeVal p6 v c * s ^ 6 + planeVal p7 v c * s ^ 7
  have hF_of_slice : ∀ (c : Fin 9),
      checkSliceC (buildSliceV p0 p1 p2 p3 p4 p5 p6 p7 c) bx.tree = true → 0 ≤ F c := by
    intro c hc
    have g := checkSliceC_sound hc hs hv
    simp only [buildSliceV, withVec5_eq, evalBern4_real_eq] at g
    have h12 : 12 * F c =
        12 * planeVal p0 v c + 12 * planeVal p1 v c * s + 12 * planeVal p2 v c * s ^ 2 +
        12 * planeVal p3 v c * s ^ 3 + 12 * planeVal p4 v c * s ^ 4 +
        12 * planeVal p5 v c * s ^ 5 + 12 * planeVal p6 v c * s ^ 6 +
        12 * planeVal p7 v c * s ^ 7 := by dsimp only [F]; ring
    change 0 ≤ 12 * planeVal p0 v c + 12 * planeVal p1 v c * s + 12 * planeVal p2 v c * s ^ 2 +
        12 * planeVal p3 v c * s ^ 3 + 12 * planeVal p4 v c * s ^ 4 +
        12 * planeVal p5 v c * s ^ 5 + 12 * planeVal p6 v c * s ^ 6 +
        12 * planeVal p7 v c * s ^ 7 at g
    linarith
  have hF0 := hF_of_slice ⟨0, by decide⟩ hc0
  have hF1 := hF_of_slice ⟨1, by decide⟩ hc1
  have hF2 := hF_of_slice ⟨2, by decide⟩ hc2
  have hF3 := hF_of_slice ⟨3, by decide⟩ hc3
  have hF4 := hF_of_slice ⟨4, by decide⟩ hc4
  have hF5 := hF_of_slice ⟨5, by decide⟩ hc5
  have hF6 := hF_of_slice ⟨6, by decide⟩ hc6
  have hF7 := hF_of_slice ⟨7, by decide⟩ hc7
  have hF8 := hF_of_slice ⟨8, by decide⟩ hc8
  have ht0 : 0 ≤ t := ht.1
  have h1mt : 0 ≤ 1 - t := by linarith [ht.2]
  have hsum_nn : 0 ≤
      F ⟨0, by decide⟩ * (1 - t) ^ 8 +
      8 * F ⟨1, by decide⟩ * t * (1 - t) ^ 7 +
      28 * F ⟨2, by decide⟩ * t ^ 2 * (1 - t) ^ 6 +
      56 * F ⟨3, by decide⟩ * t ^ 3 * (1 - t) ^ 5 +
      70 * F ⟨4, by decide⟩ * t ^ 4 * (1 - t) ^ 4 +
      56 * F ⟨5, by decide⟩ * t ^ 5 * (1 - t) ^ 3 +
      28 * F ⟨6, by decide⟩ * t ^ 6 * (1 - t) ^ 2 +
      8 * F ⟨7, by decide⟩ * t ^ 7 * (1 - t) +
      F ⟨8, by decide⟩ * t ^ 8 := by positivity
  -- Split linearly across the 8 planes `p0..p7` and apply `bern8_plane_sum` to each!
  have hsplit :
      F ⟨0, by decide⟩ * (1 - t) ^ 8 +
      8 * F ⟨1, by decide⟩ * t * (1 - t) ^ 7 +
      28 * F ⟨2, by decide⟩ * t ^ 2 * (1 - t) ^ 6 +
      56 * F ⟨3, by decide⟩ * t ^ 3 * (1 - t) ^ 5 +
      70 * F ⟨4, by decide⟩ * t ^ 4 * (1 - t) ^ 4 +
      56 * F ⟨5, by decide⟩ * t ^ 5 * (1 - t) ^ 3 +
      28 * F ⟨6, by decide⟩ * t ^ 6 * (1 - t) ^ 2 +
      8 * F ⟨7, by decide⟩ * t ^ 7 * (1 - t) +
      F ⟨8, by decide⟩ * t ^ 8 =
      (evalBern8 p0.r0 t + evalBern8 p0.r1 t * v + evalBern8 p0.r2 t * v ^ 2 + evalBern8 p0.r3 t * v ^ 3 + evalBern8 p0.r4 t * v ^ 4) +
      (evalBern8 p1.r0 t + evalBern8 p1.r1 t * v + evalBern8 p1.r2 t * v ^ 2 + evalBern8 p1.r3 t * v ^ 3 + evalBern8 p1.r4 t * v ^ 4) * s +
      (evalBern8 p2.r0 t + evalBern8 p2.r1 t * v + evalBern8 p2.r2 t * v ^ 2 + evalBern8 p2.r3 t * v ^ 3 + evalBern8 p2.r4 t * v ^ 4) * s ^ 2 +
      (evalBern8 p3.r0 t + evalBern8 p3.r1 t * v + evalBern8 p3.r2 t * v ^ 2 + evalBern8 p3.r3 t * v ^ 3 + evalBern8 p3.r4 t * v ^ 4) * s ^ 3 +
      (evalBern8 p4.r0 t + evalBern8 p4.r1 t * v + evalBern8 p4.r2 t * v ^ 2 + evalBern8 p4.r3 t * v ^ 3 + evalBern8 p4.r4 t * v ^ 4) * s ^ 4 +
      (evalBern8 p5.r0 t + evalBern8 p5.r1 t * v + evalBern8 p5.r2 t * v ^ 2 + evalBern8 p5.r3 t * v ^ 3 + evalBern8 p5.r4 t * v ^ 4) * s ^ 5 +
      (evalBern8 p6.r0 t + evalBern8 p6.r1 t * v + evalBern8 p6.r2 t * v ^ 2 + evalBern8 p6.r3 t * v ^ 3 + evalBern8 p6.r4 t * v ^ 4) * s ^ 6 +
      (evalBern8 p7.r0 t + evalBern8 p7.r1 t * v + evalBern8 p7.r2 t * v ^ 2 + evalBern8 p7.r3 t * v ^ 3 + evalBern8 p7.r4 t * v ^ 4) * s ^ 7 := by
    rw [← bern8_plane_sum p0, ← bern8_plane_sum p1, ← bern8_plane_sum p2, ← bern8_plane_sum p3,
        ← bern8_plane_sum p4, ← bern8_plane_sum p5, ← bern8_plane_sum p6, ← bern8_plane_sum p7]
    dsimp only [F]; ring
  rw [hsplit] at hsum_nn
  set r : ℝ := ((bx.rlNum : ℝ) + ((bx.rhNum - bx.rlNum : ℕ) : ℝ) * t) / (bx.rDen : ℝ)
  have hdenR : (bx.rDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  have hstepT_eval : ∀ (i j : ℕ),
      evalBern8 (stepT bx i j) t = 280 * (bx.rDen : ℝ) ^ 8 * evalMon9 (dualMonRow bx i j) r := by
    intro i j
    unfold stepT
    rw [evalBern8_monToBern8, evalMon9_subLinear8 (hd := by simpa using hdenR)]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.sub_eq, r]
    ring
  have hplane_eval : ∀ (i : ℕ),
      let p := buildPlaneT bx i
      (evalBern8 p.r0 t + evalBern8 p.r1 t * v + evalBern8 p.r2 t * v ^ 2 +
       evalBern8 p.r3 t * v ^ 3 + evalBern8 p.r4 t * v ^ 4) =
      280 * (bx.rDen : ℝ) ^ 8 *
        (evalMon9 (dualMonRow bx i 0) r + evalMon9 (dualMonRow bx i 1) r * v +
         evalMon9 (dualMonRow bx i 2) r * v ^ 2 + evalMon9 (dualMonRow bx i 3) r * v ^ 3 +
         evalMon9 (dualMonRow bx i 4) r * v ^ 4) := by
    intro i
    simp only [buildPlaneT, withVec9_eq, hstepT_eval]
    ring
  have hfac : 280 * (bx.rDen : ℝ) ^ 8 * evalDualMon3D bx s v r =
      (evalBern8 p0.r0 t + evalBern8 p0.r1 t * v + evalBern8 p0.r2 t * v ^ 2 + evalBern8 p0.r3 t * v ^ 3 + evalBern8 p0.r4 t * v ^ 4) +
      (evalBern8 p1.r0 t + evalBern8 p1.r1 t * v + evalBern8 p1.r2 t * v ^ 2 + evalBern8 p1.r3 t * v ^ 3 + evalBern8 p1.r4 t * v ^ 4) * s +
      (evalBern8 p2.r0 t + evalBern8 p2.r1 t * v + evalBern8 p2.r2 t * v ^ 2 + evalBern8 p2.r3 t * v ^ 3 + evalBern8 p2.r4 t * v ^ 4) * s ^ 2 +
      (evalBern8 p3.r0 t + evalBern8 p3.r1 t * v + evalBern8 p3.r2 t * v ^ 2 + evalBern8 p3.r3 t * v ^ 3 + evalBern8 p3.r4 t * v ^ 4) * s ^ 3 +
      (evalBern8 p4.r0 t + evalBern8 p4.r1 t * v + evalBern8 p4.r2 t * v ^ 2 + evalBern8 p4.r3 t * v ^ 3 + evalBern8 p4.r4 t * v ^ 4) * s ^ 4 +
      (evalBern8 p5.r0 t + evalBern8 p5.r1 t * v + evalBern8 p5.r2 t * v ^ 2 + evalBern8 p5.r3 t * v ^ 3 + evalBern8 p5.r4 t * v ^ 4) * s ^ 5 +
      (evalBern8 p6.r0 t + evalBern8 p6.r1 t * v + evalBern8 p6.r2 t * v ^ 2 + evalBern8 p6.r3 t * v ^ 3 + evalBern8 p6.r4 t * v ^ 4) * s ^ 6 +
      (evalBern8 p7.r0 t + evalBern8 p7.r1 t * v + evalBern8 p7.r2 t * v ^ 2 + evalBern8 p7.r3 t * v ^ 3 + evalBern8 p7.r4 t * v ^ 4) * s ^ 7 := by
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, hplane_eval]
    unfold evalDualMon3D; ring
  rw [← hfac] at hsum_nn
  have hpos : (0 : ℝ) < 280 * (bx.rDen : ℝ) ^ 8 := by
    have : (0 : ℝ) < (bx.rDen : ℝ) := Nat.cast_pos.mpr hden
    positivity
  exact nonneg_of_mul_nonneg_right hsum_nn hpos

private lemma evalMon9_zero (r : ℝ) :
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r = 0 := by
  unfold evalMon9; norm_num

private lemma evalDualPlane0 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 0 0) r + evalMon9 (dualMonRow bx 0 1) r * v +
    evalMon9 (dualMonRow bx 0 2) r * v ^ 2 + evalMon9 (dualMonRow bx 0 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 0 4) r * v ^ 4 =
    8 * (bx.c0 : ℝ) + 8 * (bx.cR : ℝ) - 8 * (bx.cR : ℝ) * r +
      576000 * r ^ 2 + 4032000 * r ^ 4 + 4032000 * r ^ 6 + 576000 * r ^ 8 := by
  change evalMon9 ⟨0 + (8 * bx.c0 + 8 * bx.cR), 0 + -(8 * bx.cR), 576000, 0, 4032000, 0, 4032000, 0, 576000⟩ r +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v + evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 2 +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 + evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  rw [evalMon9_zero]; unfold evalMon9; push_cast; ring

private lemma evalDualPlane1 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 1 0) r + evalMon9 (dualMonRow bx 1 1) r * v +
    evalMon9 (dualMonRow bx 1 2) r * v ^ 2 + evalMon9 (dualMonRow bx 1 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 1 4) r * v ^ 4 =
    (4 * (bx.c1 : ℝ) - 288000 * r ^ 2 - 6048000 * r ^ 4 - 10080000 * r ^ 6 - 2016000 * r ^ 8) +
      (4 * (bx.c1 : ℝ) + 8 * (bx.c6 : ℝ) - 288000 - 6048000 * r ^ 2 - 10080000 * r ^ 4 - 2016000 * r ^ 6) * v := by
  change evalMon9 ⟨0 + 4 * bx.c1, 0, -288000, 0, -6048000, 0, -10080000, 0, -2016000⟩ r +
    evalMon9 ⟨-288000 + (4 * bx.c1 + 8 * bx.c6), 0, -6048000, 0, -10080000, 0, -2016000, 0, 0⟩ r * v +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 2 + evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  rw [evalMon9_zero]; unfold evalMon9; push_cast; ring

private lemma evalDualPlane2 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 2 0) r + evalMon9 (dualMonRow bx 2 1) r * v +
    evalMon9 (dualMonRow bx 2 2) r * v ^ 2 + evalMon9 (dualMonRow bx 2 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 2 4) r * v ^ 4 =
    (4032000 * r ^ 4 + 13440000 * r ^ 6 + 4032000 * r ^ 8) +
      (12096000 * r ^ 2 + 40320000 * r ^ 4 + 12096000 * r ^ 6) * v := by
  change evalMon9 ⟨0, 0, 0, 0, 4032000, 0, 13440000, 0, 4032000⟩ r +
    evalMon9 ⟨0, 0, 12096000, 0, 40320000, 0, 12096000, 0, 0⟩ r * v +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 2 + evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  rw [evalMon9_zero]; unfold evalMon9; push_cast; ring

private lemma evalDualPlane3 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 3 0) r + evalMon9 (dualMonRow bx 3 1) r * v +
    evalMon9 (dualMonRow bx 3 2) r * v ^ 2 + evalMon9 (dualMonRow bx 3 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 3 4) r * v ^ 4 =
    ((bx.c3 : ℝ) - 1008000 * r ^ 4 - 10080000 * r ^ 6 - 5040000 * r ^ 8) +
      (6 * (bx.c3 : ℝ) - 6048000 * r ^ 2 - 60480000 * r ^ 4 - 30240000 * r ^ 6) * v +
      ((bx.c3 : ℝ) - 1008000 - 10080000 * r ^ 2 - 5040000 * r ^ 4) * v ^ 2 := by
  change evalMon9 ⟨0 + bx.c3, 0, 0, 0, -1008000, 0, -10080000, 0, -5040000⟩ r +
    evalMon9 ⟨0 + 6 * bx.c3, 0, -6048000, 0, -60480000, 0, -30240000, 0, 0⟩ r * v +
    evalMon9 ⟨-1008000 + bx.c3, 0, -10080000, 0, -5040000, 0, 0, 0, 0⟩ r * v ^ 2 +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 + evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  rw [evalMon9_zero]; unfold evalMon9; push_cast; ring

private lemma evalDualPlane4 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 4 0) r + evalMon9 (dualMonRow bx 4 1) r * v +
    evalMon9 (dualMonRow bx 4 2) r * v ^ 2 + evalMon9 (dualMonRow bx 4 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 4 4) r * v ^ 4 =
    (4032000 * r ^ 6 + 4032000 * r ^ 8) +
      (40320000 * r ^ 4 + 40320000 * r ^ 6) * v +
      (20160000 * r ^ 2 + 20160000 * r ^ 4) * v ^ 2 := by
  change evalMon9 ⟨0, 0, 0, 0, 0, 0, 4032000, 0, 4032000⟩ r +
    evalMon9 ⟨0, 0, 0, 0, 40320000, 0, 40320000, 0, 0⟩ r * v +
    evalMon9 ⟨0, 0, 20160000, 0, 20160000, 0, 0, 0, 0⟩ r * v ^ 2 +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 + evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  rw [evalMon9_zero]; unfold evalMon9; push_cast; ring

private lemma evalDualPlane5 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 5 0) r + evalMon9 (dualMonRow bx 5 1) r * v +
    evalMon9 (dualMonRow bx 5 2) r * v ^ 2 + evalMon9 (dualMonRow bx 5 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 5 4) r * v ^ 4 =
    (-672000 * r ^ 6 - 2016000 * r ^ 8) +
      (-10080000 * r ^ 4 - 30240000 * r ^ 6) * v +
      (-10080000 * r ^ 2 - 30240000 * r ^ 4) * v ^ 2 +
      (-672000 - 2016000 * r ^ 2) * v ^ 3 := by
  change evalMon9 ⟨0, 0, 0, 0, 0, 0, -672000, 0, -2016000⟩ r +
    evalMon9 ⟨0, 0, 0, 0, -10080000, 0, -30240000, 0, 0⟩ r * v +
    evalMon9 ⟨0, 0, -10080000, 0, -30240000, 0, 0, 0, 0⟩ r * v ^ 2 +
    evalMon9 ⟨-672000, 0, -2016000, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  rw [evalMon9_zero]; unfold evalMon9; push_cast; ring

private lemma evalDualPlane6 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 6 0) r + evalMon9 (dualMonRow bx 6 1) r * v +
    evalMon9 (dualMonRow bx 6 2) r * v ^ 2 + evalMon9 (dualMonRow bx 6 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 6 4) r * v ^ 4 =
    (576000 * r ^ 8) + (12096000 * r ^ 6) * v + (20160000 * r ^ 4) * v ^ 2 +
      (4032000 * r ^ 2) * v ^ 3 := by
  change evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 576000⟩ r +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 12096000, 0, 0⟩ r * v +
    evalMon9 ⟨0, 0, 0, 0, 20160000, 0, 0, 0, 0⟩ r * v ^ 2 +
    evalMon9 ⟨0, 0, 4032000, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  rw [evalMon9_zero]; unfold evalMon9; push_cast; ring

private lemma evalDualPlane7 (bx : NDPolyBox) (v r : ℝ) :
    evalMon9 (dualMonRow bx 7 0) r + evalMon9 (dualMonRow bx 7 1) r * v +
    evalMon9 (dualMonRow bx 7 2) r * v ^ 2 + evalMon9 (dualMonRow bx 7 3) r * v ^ 3 +
    evalMon9 (dualMonRow bx 7 4) r * v ^ 4 =
    (-72000 * r ^ 8) + (-2016000 * r ^ 6) * v + (-5040000 * r ^ 4) * v ^ 2 +
      (-2016000 * r ^ 2) * v ^ 3 + (-72000) * v ^ 4 := by
  change evalMon9 ⟨0, 0, 0, 0, 0, 0, 0, 0, -72000⟩ r +
    evalMon9 ⟨0, 0, 0, 0, 0, 0, -2016000, 0, 0⟩ r * v +
    evalMon9 ⟨0, 0, 0, 0, -5040000, 0, 0, 0, 0⟩ r * v ^ 2 +
    evalMon9 ⟨0, 0, -2016000, 0, 0, 0, 0, 0, 0⟩ r * v ^ 3 +
    evalMon9 ⟨-72000, 0, 0, 0, 0, 0, 0, 0, 0⟩ r * v ^ 4 = _
  unfold evalMon9; push_cast; ring

/-- Exact polynomial identity connecting `s * evalDualMon3D bx s ((2u - 1)²) r` to `H9 r (su) (s(1-u))`. -/
private lemma s_mul_evalDualMon3D (bx : NDPolyBox) (s u r : ℝ) :
    s * evalDualMon3D bx s ((2 * u - 1) ^ 2) r =
      8000 * (-H9 r (s * u) (s * (1 - u)) +
        ((bx.c0 : ℝ) / 1000) * s +
        ((bx.c1 : ℝ) / 1000) * ((s * u) ^ 2 + (s * (1 - u)) ^ 2) +
        ((bx.c3 : ℝ) / 1000) * ((s * u) ^ 4 + (s * (1 - u)) ^ 4) +
        ((bx.c6 : ℝ) / 1000) * (s * u - s * (1 - u)) ^ 2 +
        ((bx.cR : ℝ) / 1000) * (1 - r) * s) := by
  unfold evalDualMon3D
  dsimp only
  rw [evalDualPlane0, evalDualPlane1, evalDualPlane2, evalDualPlane3,
      evalDualPlane4, evalDualPlane5, evalDualPlane6, evalDualPlane7]
  unfold H9 YuQ9.Spec.F9
  ring

/-- **Pointwise Simplex Soundness of `checkNDPoly`**:
If `checkNDPoly bx = true`, then for all `r ∈ [rl, rh]` and all `(p, q)` in the simplex
`Δ₂ = {p, q ≥ 0 : p + q ≤ 1}`:
`H₉(r, p, q) ≤ c₀(p + q) + c₁(p² + q²) + c₃(p⁴ + q⁴) + c₆(p - q)² + c_R(1 - r)(p + q)`. -/
theorem checkNDPoly_simplex_bound {bx : NDPolyBox}
    (hok : checkNDPoly bx = true) (hrlh : bx.rlNum < bx.rhNum) (hden : 0 < bx.rDen)
    {r p q : ℝ}
    (hr_lo : (bx.rlNum : ℝ) / (bx.rDen : ℝ) ≤ r) (hr_hi : r ≤ (bx.rhNum : ℝ) / (bx.rDen : ℝ))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    H9 r p q ≤
      ((bx.c0 : ℝ) / 1000) * (p + q) +
      ((bx.c1 : ℝ) / 1000) * (p ^ 2 + q ^ 2) +
      ((bx.c3 : ℝ) / 1000) * (p ^ 4 + q ^ 4) +
      ((bx.c6 : ℝ) / 1000) * (p - q) ^ 2 +
      ((bx.cR : ℝ) / 1000) * (1 - r) * (p + q) := by
  set s : ℝ := p + q
  have hs0 : 0 ≤ s := add_nonneg hp hq
  rcases hs0.eq_or_lt with hs_zero | hs_pos
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    rw [← hs_zero, hp0, hq0]
    simp only [H9, add_zero, sub_zero, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0)]
    linarith
  set u : ℝ := p / s
  have hu0 : 0 ≤ u := div_nonneg hp hs_pos.le
  have hu1 : u ≤ 1 := (div_le_one hs_pos).mpr (by simp only [s]; linarith)
  have hp_eq : p = s * u := by simp only [u]; field_simp [hs_pos.ne']
  have hq_eq : q = s * (1 - u) := by linarith [hp_eq, show s = p + q from rfl]
  set v : ℝ := (2 * u - 1) ^ 2
  have hv0 : 0 ≤ v := sq_nonneg _
  have hv1 : v ≤ 1 := by
    have h1 : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show v = |2 * u - 1| ^ 2 by simp only [v, sq_abs]]
    exact pow_le_one₀ (abs_nonneg _) h1
  have hdr_pos : (0 : ℝ) < ((bx.rhNum - bx.rlNum : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hrlh)
  have hden_pos : (0 : ℝ) < (bx.rDen : ℝ) := Nat.cast_pos.mpr hden
  set t : ℝ := (r * (bx.rDen : ℝ) - (bx.rlNum : ℝ)) / ((bx.rhNum - bx.rlNum : ℕ) : ℝ)
  have ht0 : 0 ≤ t := by
    refine div_nonneg ?_ hdr_pos.le
    have := (div_le_iff₀ hden_pos).mp hr_lo
    linarith
  have ht1 : t ≤ 1 := by
    refine (div_le_one hdr_pos).mpr ?_
    have := (le_div_iff₀ hden_pos).mp hr_hi
    rw [Nat.cast_sub hrlh.le]; linarith
  have hr_eq : r = ((bx.rlNum : ℝ) + ((bx.rhNum - bx.rlNum : ℕ) : ℝ) * t) / (bx.rDen : ℝ) := by
    simp only [t]; field_simp [hdr_pos.ne', hden_pos.ne']; ring
  have hnn := checkNDPoly_eval_nonneg hok hrlh.le hden ⟨hs0, hpq⟩ ⟨hv0, hv1⟩ ⟨ht0, ht1⟩
  rw [← hr_eq] at hnn
  have hprod : 0 ≤ s * evalDualMon3D bx s v r := mul_nonneg hs0 hnn
  rw [show v = (2 * u - 1) ^ 2 from rfl, s_mul_evalDualMon3D, ← hp_eq, ← hq_eq] at hprod
  have hs_pq : s = p + q := rfl
  rw [hs_pq] at hprod
  linarith

/-! ## 5. Real Soundness of `Ball96Ext` Expectation Checks -/

/-- Analytic tail expectation coefficient is strictly negative:
`-450 * 16 * (1 - (1/32)^(1/16)) + 1152 < 0`. -/
theorem claim3_tail_exp_neg :
    (-450 : ℝ) * (16 * (1 - (1 / 32 : ℝ) ^ ((1 : ℝ) / 16))) + 1152 < 0 := by
  have hok := checkTailExp_ok
  unfold checkNDTailExp at hok
  have hd : Bmem (B.ofRat 1 32) (1 / 32 : ℝ) := by simpa using Bmem_ofRat 1 32
  have he : Bmem (B.ofRat 1 16) (1 / 16 : ℝ) := by simpa using Bmem_ofRat 1 16
  have hfac : Bmem (B.mul (B.ofInt 16) (B.sub B.one (B.rpow (B.ofRat 1 32) (B.ofRat 1 16))))
      (16 * (1 - (1 / 32 : ℝ) ^ ((1 : ℝ) / 16))) :=
    Bmem_mul (by simpa using Bmem_ofInt 16) (Bmem_sub Bmem_one (Bmem_rpow hd he))
  have hval := Bmem_add (Bmem_mul (by simpa using Bmem_ofInt (-450)) hfac) (by simpa using Bmem_ofInt 1152)
  exact B.lt_sound hok hval Bmem_zero

/-- Interior box expectation upper bound at `r = rh` is strictly negative for all `k : Fin 16`. -/
theorem claim3_interior_exp_neg (k : Fin 16) :
    let bx := ndBoxes k
    let rh : ℝ := (bx.rhNum : ℝ) / (bx.rDen : ℝ)
    ((bx.c0 : ℝ) / 1000) +
    ((bx.c1 : ℝ) / 1000) * (1 / 32 : ℝ) ^ ((1 - rh ^ 2) / (1 + rh ^ 2)) +
    ((bx.c3 : ℝ) / 1000) * (1 / 32 : ℝ) ^ (3 * (1 - rh ^ 2) / (1 + 3 * rh ^ 2)) +
    ((bx.c6 : ℝ) / 1000) * rh ^ 2 < 0 := by
  intro bx rh
  have hok := checkInteriorExp_ok k
  change checkNDExp bx = true at hok
  unfold checkNDExp at hok
  rw [B.withStrict_eq, B.withStrict_eq] at hok
  have hrh : Bmem (B.ofRat (Int.ofNat bx.rhNum) bx.rDen) rh := by
    simpa [rh] using Bmem_ofRat (Int.ofNat bx.rhNum) bx.rDen
  have hrh2 := Bmem_sq hrh
  have hd : Bmem (B.ofRat 1 32) (1 / 32 : ℝ) := by simpa using Bmem_ofRat 1 32
  have he1 : Bmem (B.div (B.sub B.one (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)))
      (B.add B.one (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)))) ((1 - rh ^ 2) / (1 + rh ^ 2)) :=
    Bmem_div (Bmem_sub Bmem_one hrh2) (Bmem_add Bmem_one hrh2)
  have he3 : Bmem (B.div (B.mul B.three (B.sub B.one (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen))))
      (B.add B.one (B.mul B.three (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)))))
      (3 * (1 - rh ^ 2) / (1 + 3 * rh ^ 2)) :=
    Bmem_div (Bmem_mul Bmem_three (Bmem_sub Bmem_one hrh2)) (Bmem_add Bmem_one (Bmem_mul Bmem_three hrh2))
  have ht0 : Bmem (B.ofRat bx.c0 1000) ((bx.c0 : ℝ) / 1000) := by simpa using Bmem_ofRat bx.c0 1000
  have ht1 : Bmem (B.mul (B.ofRat bx.c1 1000) (B.rpow (B.ofRat 1 32) _))
      (((bx.c1 : ℝ) / 1000) * (1 / 32 : ℝ) ^ ((1 - rh ^ 2) / (1 + rh ^ 2))) :=
    Bmem_mul (by simpa using Bmem_ofRat bx.c1 1000) (Bmem_rpow hd he1)
  have ht3 : Bmem (B.mul (B.ofRat bx.c3 1000) (B.rpow (B.ofRat 1 32) _))
      (((bx.c3 : ℝ) / 1000) * (1 / 32 : ℝ) ^ (3 * (1 - rh ^ 2) / (1 + 3 * rh ^ 2))) :=
    Bmem_mul (by simpa using Bmem_ofRat bx.c3 1000) (Bmem_rpow hd he3)
  have ht6 : Bmem (B.mul (B.ofRat bx.c6 1000) (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)))
      (((bx.c6 : ℝ) / 1000) * rh ^ 2) :=
    Bmem_mul (by simpa using Bmem_ofRat bx.c6 1000) hrh2
  exact B.lt_sound hok (Bmem_add (Bmem_add (Bmem_add ht0 ht1) ht3) ht6) Bmem_zero

end YuQ9.Exterior


