-- Prove2me | solution 1 for Helfgott.intervalIntegral_norm_le_sqrt_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:12:32.678173+00:00
-- url     : https://prove2.me/submissions/82965934-846c-4864-828d-6820eba26356

import Mathlib
open Complex MeasureTheory Set Filter
open scoped Real

theorem solution {g : ℝ → ℂ} (hg : Continuous g)
    (hg2 : Integrable fun t => ‖g t‖ ^ 2) {A : ℝ} (hA : 0 < A) (hgA : ∫ t, ‖g t‖ ^ 2 ≤ A)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, ‖g t‖ ≤ √(A * (b - a)) := by
  set L := b - a with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set s := √(A * L) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = A * L := Real.sq_sqrt (by positivity)
  set c := s / L with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ t, ‖g t‖ ≤ ‖g t‖ ^ 2 / (2 * c) + c / 2 := by
    intro t
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g t‖ - c)]
  have hgc := hg
  have i1 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c)) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2).intervalIntegrable _ _
  have h1 : ∫ t in a..b, ‖g t‖ ≤ ∫ t in a..b, (‖g t‖ ^ 2 / (2 * c) + c / 2) :=
    intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _) i2 fun t _ => hpt t
  have h2 : ∫ t in a..b, ‖g t‖ ^ 2 ≤ A := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact (setIntegral_le_integral hg2 (Eventually.of_forall fun t => by positivity)).trans hgA
  rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const,
    smul_eq_mul] at h1
  have h3 : (∫ t in a..b, ‖g t‖ ^ 2) / (2 * c) ≤ A / (2 * c) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : A / (2 * c) + (b - a) * (c / 2) = s := by
    rw [← hL, hc]; field_simp; nlinarith [hs2]
  linarith
