-- Prove2me | solution 1 for MinModulusMission.ordered_window_negative_excess_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T17:36:51.392715+00:00
-- url     : https://prove2.me/submissions/04c9f752-5c7f-446f-947d-1ce3de7336b8

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Finset
open scoped BigOperators Interval

namespace WindowNegative

noncomputable def ratio (a : ℕ) : ℝ :=
  4 * (a + 1) * ∫ u in (0 : ℝ)..(1 / 2),
    ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a

theorem kernel_expansion (a : ℕ) (z : ℝ) :
    (1 - 4 * z ^ 2) ^ a =
      ∑ k ∈ range (a + 1), (-4 : ℝ) ^ k * a.choose k * z ^ (2 * k) := by
  have h := add_pow ((-4 : ℝ) * z ^ 2) 1 a
  convert h using 1
  · congr 1
    ring
  · apply sum_congr rfl
    intro k _
    simp only [one_pow, mul_one, mul_pow, ← pow_mul]
    ring

theorem kernel_integral (a : ℕ) (u : ℝ) :
    (∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a) =
      ∑ k ∈ range (a + 1), (-4 : ℝ) ^ k * a.choose k *
        (((1 / 2 : ℝ) ^ (2 * k + 1) - (u ^ 2 / 2) ^ (2 * k + 1)) / (2 * k + 1)) := by
  simp_rw [kernel_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_cast
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem integral_tail_monomial (k : ℕ) :
    (∫ u in (0 : ℝ)..(1 / 2), (u ^ 2 / 2) ^ (2 * k + 1)) =
      (1 / 2 : ℝ) ^ (2 * k + 1) *
        ((1 / 2 : ℝ) ^ (4 * k + 3) / (4 * k + 3)) := by
  have he (u : ℝ) : (u ^ 2 / 2) ^ (2 * k + 1) =
      (1 / 2 : ℝ) ^ (2 * k + 1) * u ^ (4 * k + 2) := by
    rw [div_pow, ← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by omega]
    simp only [div_pow, one_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]
  norm_num
  ring

theorem ratio_exact (a : ℕ) : ratio a =
    4 * (a + 1) * ∑ k ∈ range (a + 1), (-4 : ℝ) ^ k * a.choose k *
      (((1 / 2 : ℝ) ^ (2 * k + 1) / 2 -
        (1 / 2 : ℝ) ^ (2 * k + 1) * ((1 / 2 : ℝ) ^ (4 * k + 3) / (4 * k + 3))) /
        (2 * k + 1)) := by
  unfold ratio
  simp_rw [kernel_integral]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), integral_tail_monomial]
    simp [intervalIntegral.integral_const]
    ring_nf
    simp
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem small_ratio {a : ℕ} (ha : 1 ≤ a) (ha16 : a < 16) :
    (397 / 384 : ℝ) ≤ ratio a := by
  rw [ratio_exact]
  interval_cases a <;> norm_num [Finset.sum_range_succ, Nat.choose]

theorem inner_continuous (a : ℕ) :
    Continuous (fun u : ℝ => ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a) := by
  simp_rw [kernel_integral]
  fun_prop

theorem inner_nonneg (a : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a := by
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro z hz
  have hz0 : 0 ≤ z := by nlinarith [sq_nonneg u, hz.1]
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [hz.2]
  exact pow_nonneg (by linarith) a

theorem inner_tail_lower (a : ℕ) {q u : ℝ} (hq : 2 ≤ q) (ha : q ^ 4 = (a : ℝ))
    (hu : u ∈ Icc (0 : ℝ) (1 / q)) :
    1 / (3 * q ^ 2) - u ^ 2 / 2 + q ^ 4 * u ^ 6 / 6 ≤
      ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hq2 : 0 < q ^ 2 := by positivity
  have hqu : u * q ≤ 1 := (le_div_iff₀ hq0).mp hu.2
  have hqu0 : 0 ≤ u * q := mul_nonneg hu.1 hq0.le
  have hu2 : u ^ 2 / 2 ≤ 1 / (2 * q ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * q ^ 2)).mpr
    nlinarith [sq_nonneg (u * q - 1)]
  have hr : 1 / (2 * q ^ 2) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * q ^ 2)).mpr
    nlinarith
  have hp := intervalIntegral.integral_mono_on (μ := volume) hu2
    (f := fun z => 1 - 4 * (a : ℝ) * z ^ 2)
    (g := fun z => (1 - 4 * z ^ 2) ^ a)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) (fun z hz => by
      have hz0 : 0 ≤ z := by nlinarith [sq_nonneg u, hz.1]
      have hz1 : z ≤ 1 / 2 := hz.2.trans hr
      have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith
      have h := one_add_mul_le_pow (a := -4 * z ^ 2) (by linarith) a
      have he : 1 + (-4 * z ^ 2) = 1 - 4 * z ^ 2 := by ring
      rw [he] at h
      nlinarith)
  have hp' := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun z => (1 - 4 * z ^ 2) ^ a) (le_refl (u ^ 2 / 2)) hu2 hr
    (MeasureTheory.ae_restrict_mem measurableSet_Ioc |>.mono fun z hz => by
      have hz0 : 0 ≤ z := by nlinarith [sq_nonneg u, hz.1.le]
      have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [hz.2]
      exact pow_nonneg (by linarith) a)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have he : (∫ z in (u ^ 2 / 2)..(1 / (2 * q ^ 2)), 1 - 4 * (a : ℝ) * z ^ 2) =
      1 / (3 * q ^ 2) - u ^ 2 / 2 + q ^ 4 * u ^ 6 / 6 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, integral_pow]
    rw [← ha]
    norm_num
    field_simp
    <;> ring
  rw [← he]
  exact hp.trans hp'

theorem ratio_tail_of_root (a : ℕ) {q : ℝ} (hq : 2 ≤ q) (ha : q ^ 4 = (a : ℝ)) :
    (32 / 21 : ℝ) ≤ ratio a := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hr0 : 0 ≤ 1 / q := by positivity
  have hr : 1 / q ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hq0).mpr
    linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) hr0
    (f := fun u => 1 / (3 * q ^ 2) - u ^ 2 / 2 + q ^ 4 * u ^ 6 / 6)
    (g := fun u => ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a)
    (by apply Continuous.intervalIntegrable; fun_prop)
    ((inner_continuous a).intervalIntegrable ..)
    (fun u hu => inner_tail_lower a hq ha hu)
  have h' := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun u => ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a)
    (le_refl (0 : ℝ)) hr0 hr
    (MeasureTheory.ae_restrict_mem measurableSet_Ioc |>.mono fun u hu =>
      inner_nonneg a ⟨hu.1.le, hu.2⟩)
    ((inner_continuous a).intervalIntegrable ..)
  have he : q ^ 3 * (∫ u in (0 : ℝ)..(1 / q),
      1 / (3 * q ^ 2) - u ^ 2 / 2 + q ^ 4 * u ^ 6 / 6) = 4 / 21 := by
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_pow, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    field_simp
    <;> ring
  have hm := mul_le_mul_of_nonneg_left (h.trans h') (show 0 ≤ q ^ 3 by positivity)
  rw [he] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * ((a : ℝ) + 1) by positivity)
  have hqpow : 2 * q ^ 3 ≤ q ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q ^ 3 by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < q ^ 3 by positivity)).mp
  unfold ratio
  nlinarith

theorem ratio_tail {a : ℕ} (ha : 16 ≤ a) : (32 / 21 : ℝ) ≤ ratio a := by
  let r := Real.sqrt (a : ℝ)
  let q := Real.sqrt r
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0
  have ha' : (16 : ℝ) ≤ a := by exact_mod_cast ha
  have hr4 : 4 ≤ r := by nlinarith
  have hq : 2 ≤ q := by nlinarith
  apply ratio_tail_of_root a hq
  nlinarith [sq_nonneg (q ^ 2 - r)]

/-- The negative-excess analytic estimate, using exact integration and Bernoulli. -/
theorem ratio_lower {a : ℕ} (ha : 1 ≤ a) : (397 / 384 : ℝ) ≤ ratio a := by
  by_cases h : a < 16
  · exact small_ratio ha h
  · have := ratio_tail (Nat.le_of_not_gt h)
    linarith


end WindowNegative

theorem solution (a : ℕ) (ha : 1 ≤ a) :
    (397 / 384 : ℝ) ≤ 4 * ((a : ℝ) + 1) *
      ∫ u in (0 : ℝ)..(1 / 2), ∫ z in (u ^ 2 / 2)..(1 / 2), (1 - 4 * z ^ 2) ^ a := by
  exact WindowNegative.ratio_lower ha
