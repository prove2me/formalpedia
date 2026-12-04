-- Prove2me | solution 1 for LefebvreLemmas.ineq_hermite_hadamard
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:03.829081+00:00
-- url     : https://prove2.me/submissions/e58c0ef1-53b2-4884-a7d1-75516cd5168e

import Mathlib

set_option autoImplicit false

theorem solution (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hc : ContinuousOn f (Set.Icc a b)) :
    f ((a + b) / 2) * (b - a) ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ (f a + f b) / 2 * (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hc' : ContinuousOn f (Set.uIcc a b) := by rw [Set.uIcc_of_le hab.le]; exact hc
  have hI : IntervalIntegrable f MeasureTheory.volume a b := hc'.intervalIntegrable
  have hrefl : ∀ x ∈ Set.Icc a b, a + b - x ∈ Set.Icc a b := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hgc : ContinuousOn (fun x => f (a + b - x)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    exact hc.comp (continuousOn_const.sub continuousOn_id) hrefl
  have hJ : IntervalIntegrable (fun x => f (a + b - x)) MeasureTheory.volume a b :=
    hgc.intervalIntegrable
  constructor
  · have hmid : ∀ x ∈ Set.Icc a b, f ((a + b) / 2) ≤ (f x + f (a + b - x)) / 2 := by
      intro x hx
      have := hf.2 hx (hrefl x hx) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have e : 1 / 2 * x + 1 / 2 * (a + b - x) = (a + b) / 2 := by ring
      rw [e] at this
      linarith
    have hmono := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hI.add hJ).div_const 2) hmid
    rw [intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_add hI hJ, intervalIntegral.integral_comp_sub_left f (a + b),
      add_sub_cancel_right, add_sub_cancel_left, smul_eq_mul] at hmono
    linarith
  · have hsec : ∀ x ∈ Set.Icc a b,
        f x ≤ (b * f a - a * f b) / (b - a) + x * ((f b - f a) / (b - a)) := by
      intro x hx
      have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) hba.le
      have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hba.le
      have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
      have := hf.2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le) h1 h2 hsum
      simp only [smul_eq_mul] at this
      have e : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by field_simp; ring
      have e2 : (b - x) / (b - a) * f a + (x - a) / (b - a) * f b =
          (b * f a - a * f b) / (b - a) + x * ((f b - f a) / (b - a)) := by field_simp; ring
      rw [e, e2] at this
      exact this
    have hL : IntervalIntegrable (fun x => (b * f a - a * f b) / (b - a) + x * ((f b - f a) / (b - a)))
        MeasureTheory.volume a b := by
      apply Continuous.intervalIntegrable; fun_prop
    have hmono := intervalIntegral.integral_mono_on hab.le hI hL hsec
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_id, smul_eq_mul] at hmono
    have e3 : (b - a) * ((b * f a - a * f b) / (b - a)) + (b ^ 2 - a ^ 2) / 2 *
        ((f b - f a) / (b - a)) = (f a + f b) / 2 * (b - a) := by field_simp; ring
    linarith
