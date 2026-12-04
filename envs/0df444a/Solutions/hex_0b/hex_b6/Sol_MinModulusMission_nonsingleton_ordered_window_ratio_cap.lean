-- Prove2me | solution 1 for MinModulusMission.nonsingleton_ordered_window_ratio_cap
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T23:46:34.824428+00:00
-- url     : https://prove2.me/submissions/11f25cb3-8787-4b99-bd19-0d054aa21f63

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A limitation of ordered-window certificates after singleton positive sides
are excluded. The four types (2,0), (2,1), (2,2), (2,3) alone cap every
probability mixture at 1366/1215, below the four-cycle threshold 15/13.
This is a limitation of this certificate method, not of the conjecture. -/
set_option autoImplicit false
open MeasureTheory
namespace NonsingletonWindowObstruction

noncomputable def ratio (b : ℕ) (L U : ℝ) : ℝ :=
  2 ^ (2 + b) * (L ^ b * (1 - L) ^ 2 +
    ∫ t in L..U, (b : ℝ) * t ^ (b - 1) * (1 - t) ^ 2)

theorem ratio_zero (L U : ℝ) : ratio 0 L U = 4 * (1 - L) ^ 2 := by
  norm_num [ratio]

theorem ratio_one (L U : ℝ) : ratio 1 L U =
    8 * (U - U ^ 2 + U ^ 3 / 3 - L ^ 2 + 2 * L ^ 3 / 3) := by
  have he (t : ℝ) : (1 - t) ^ 2 = 1 - 2 * t + t ^ 2 := by ring
  norm_num [ratio]
  simp_rw [he]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

theorem ratio_two (L U : ℝ) : ratio 2 L U =
    16 * (U ^ 2 - 4 * U ^ 3 / 3 + U ^ 4 / 2 - 2 * L ^ 3 / 3 + L ^ 4 / 2) := by
  have he (t : ℝ) : 2 * t * (1 - t) ^ 2 = 2 * t - 4 * t ^ 2 + 2 * t ^ 3 := by ring
  norm_num [ratio]
  simp_rw [he]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul, integral_id]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem ratio_three (L U : ℝ) : ratio 3 L U =
    32 * (U ^ 3 - 3 * U ^ 4 / 2 + 3 * U ^ 5 / 5 - L ^ 4 / 2 + 2 * L ^ 5 / 5) := by
  have he (t : ℝ) : 3 * t ^ 2 * (1 - t) ^ 2 =
      3 * t ^ 2 - 6 * t ^ 3 + 3 * t ^ 4 := by ring
  norm_num [ratio]
  simp_rw [he]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem ratio_mono_right (b : ℕ) {L U V : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V) :
    ratio b L U ≤ ratio b L V := by
  have hc : Continuous (fun t : ℝ => (b : ℝ) * t ^ (b - 1) * (1 - t) ^ 2) := by fun_prop
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable L U) (hc.intervalIntegrable U V)
  have hp := intervalIntegral.integral_nonneg (μ := volume) hUV
    (f := fun t : ℝ => (b : ℝ) * t ^ (b - 1) * (1 - t) ^ 2)
    (by intro t ht; have ht0 := hU.trans ht.1; positivity)
  unfold ratio
  have hpow : (0 : ℝ) ≤ 2 ^ (2 + b) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hpow

theorem ratio_three_left {L U : ℝ} (_hL : 0 ≤ L) (hL1 : L ≤ 1) :
    ratio 3 L U ≤ ratio 3 0 U := by
  rw [ratio_three, ratio_three]
  have hp : 0 ≤ L ^ 4 * (5 - 4 * L) := mul_nonneg (by positivity) (by linarith)
  norm_num
  nlinarith

/-- A separable sum-of-squares certificate. The three coordinates need not
be ordered for this upper bound. -/
theorem contiguous_cap {x y z : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (_hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ratio 0 z z + 2 * ratio 1 y z + 2 * ratio 2 x y + ratio 3 0 x ≤ 2732 / 405 := by
  have px : 0 ≤ (3 * x - 1) ^ 2 * (27 * x ^ 2 * (1 - x) + 6 * x + 1) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have py : 0 ≤ (2 * y - 1) ^ 2 * (4 * y * (1 - y) + 1) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have pz : 0 ≤ (2 * z - 1) ^ 2 * (5 - 4 * z) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  rw [ratio_zero, ratio_one, ratio_two, ratio_three]
  norm_num
  nlinarith

theorem pointwise_cap (L3 U3 L2 U2 L1 U1 L0 : ℝ)
    (h : 0 ≤ L3 ∧ L3 ≤ U3 ∧ U3 ≤ L2 ∧ L2 ≤ U2 ∧
      U2 ≤ L1 ∧ L1 ≤ U1 ∧ U1 ≤ L0 ∧ L0 ≤ 1) :
    ratio 0 L0 L0 + 2 * ratio 1 L1 U1 + 2 * ratio 2 L2 U2 + ratio 3 L3 U3 ≤
      2732 / 405 := by
  obtain ⟨h3, h33, h32, h22, h21, h11, h10, h0⟩ := h
  have hU3 : 0 ≤ U3 := h3.trans h33
  have hL2 : 0 ≤ L2 := hU3.trans h32
  have hU2 : 0 ≤ U2 := hL2.trans h22
  have hL1 : 0 ≤ L1 := hU2.trans h21
  have hU1 : 0 ≤ U1 := hL1.trans h11
  have hL0 : 0 ≤ L0 := hU1.trans h10
  have a := ratio_mono_right 1 (L := L1) hU1 h10
  have b := ratio_mono_right 2 (L := L2) hU2 h21
  have c := (ratio_three_left (U := U3) h3 (by linarith)).trans
    (ratio_mono_right 3 (L := 0) hU3 h32)
  have d := contiguous_cap hL2 (by linarith) hL1 (by linarith) hL0 h0
  linarith

theorem averaged_cap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L3 U3 L2 U2 L1 U1 L0 : Ω → ℝ)
    (horder : ∀ x, 0 ≤ L3 x ∧ L3 x ≤ U3 x ∧ U3 x ≤ L2 x ∧ L2 x ≤ U2 x ∧
      U2 x ≤ L1 x ∧ L1 x ≤ U1 x ∧ U1 x ≤ L0 x ∧ L0 x ≤ 1)
    (h0 : Integrable (fun x => ratio 0 (L0 x) (L0 x)) μ)
    (h1 : Integrable (fun x => ratio 1 (L1 x) (U1 x)) μ)
    (h2 : Integrable (fun x => ratio 2 (L2 x) (U2 x)) μ)
    (h3 : Integrable (fun x => ratio 3 (L3 x) (U3 x)) μ)
    (c : ℝ)
    (hc0 : c ≤ ∫ x, ratio 0 (L0 x) (L0 x) ∂μ)
    (hc1 : c ≤ ∫ x, ratio 1 (L1 x) (U1 x) ∂μ)
    (hc2 : c ≤ ∫ x, ratio 2 (L2 x) (U2 x) ∂μ)
    (hc3 : c ≤ ∫ x, ratio 3 (L3 x) (U3 x) ∂μ) : c ≤ 1366 / 1215 := by
  have h := integral_mono ((h0.add (h1.const_mul 2)).add (h2.const_mul 2) |>.add h3)
    (integrable_const (2732 / 405 : ℝ)) (fun x => pointwise_cap _ _ _ _ _ _ _ (horder x))
  simp only [Pi.add_apply] at h
  have he := integral_add ((h0.add (h1.const_mul 2)).add (h2.const_mul 2)) h3
  simp only [Pi.add_apply] at he
  have he2 := integral_add (h0.add (h1.const_mul 2)) (h2.const_mul 2)
  simp only [Pi.add_apply] at he2
  rw [he, he2, integral_add h0 (h1.const_mul 2)] at h
  simp only [integral_const_mul] at h
  simp at h
  linarith

theorem cycle_four_gap {c : ℝ} (hpos : 0 < c) (hc : c ≤ 1366 / 1215) :
    (15 : ℝ) * (1 + (1 - 1 / c) / 2) < 16 := by
  have hi : (1215 / 1366 : ℝ) ≤ 1 / c := by
    apply (le_div_iff₀ hpos).mpr
    linarith
  linarith

#print axioms averaged_cap
#print axioms cycle_four_gap
end NonsingletonWindowObstruction

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (L3 U3 L2 U2 L1 U1 L0 : Ω → ℝ)
    (horder : ∀ x, 0 ≤ L3 x ∧ L3 x ≤ U3 x ∧ U3 x ≤ L2 x ∧ L2 x ≤ U2 x ∧
      U2 x ≤ L1 x ∧ L1 x ≤ U1 x ∧ U1 x ≤ L0 x ∧ L0 x ≤ 1) :
    let R := fun (b : ℕ) (L U : ℝ) => (2 : ℝ) ^ (2 + b) *
      (L ^ b * (1 - L) ^ 2 + ∫ t in L..U, (b : ℝ) * t ^ (b - 1) * (1 - t) ^ 2)
    MeasureTheory.Integrable (fun x => R 0 (L0 x) (L0 x)) μ →
    MeasureTheory.Integrable (fun x => R 1 (L1 x) (U1 x)) μ →
    MeasureTheory.Integrable (fun x => R 2 (L2 x) (U2 x)) μ →
    MeasureTheory.Integrable (fun x => R 3 (L3 x) (U3 x)) μ →
    ∀ c : ℝ,
      c ≤ (∫ x, R 0 (L0 x) (L0 x) ∂μ) →
      c ≤ (∫ x, R 1 (L1 x) (U1 x) ∂μ) →
      c ≤ (∫ x, R 2 (L2 x) (U2 x) ∂μ) →
      c ≤ (∫ x, R 3 (L3 x) (U3 x) ∂μ) → c ≤ 1366 / 1215 := by
  dsimp only
  intro h0 h1 h2 h3 c hc0 hc1 hc2 hc3
  exact NonsingletonWindowObstruction.averaged_cap μ L3 U3 L2 U2 L1 U1 L0 horder
    h0 h1 h2 h3 c hc0 hc1 hc2 hc3

#print axioms solution
