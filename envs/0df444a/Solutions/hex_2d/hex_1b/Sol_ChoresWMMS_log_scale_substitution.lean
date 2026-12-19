-- Prove2me | solution 1 for ChoresWMMS.log_scale_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:27:02.57536+00:00
-- url     : https://prove2.me/submissions/90d426c8-bc6f-4f94-b1c8-13cbb26a86cf

import Mathlib

open MeasureTheory

theorem solution (F : ℝ → ℝ) (s ε T : ℝ) (hs : 0 < s) (hε : 0 < ε) (hT : 0 < T)
    (hint : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun t => F t / t) volume a b) :
    (∫ t in ε..T, F (s * t) / t) = (∫ t in s * ε..s * T, F t / t) ∧
    (∫ t in ε..T, (F t - F (s * t)) / t) =
      (∫ t in ε..s * ε, F t / t) - ∫ t in T..s * T, F t / t := by
  set g : ℝ → ℝ := fun t => F t / t with hg
  have hpt : ∀ t : ℝ, F (s * t) / t = s * g (s * t) := by
    intro t
    simp only [hg]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  have h1 : (∫ t in ε..T, F (s * t) / t) = ∫ t in s * ε..s * T, g t := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hs.ne']
    simp only [smul_eq_mul]
    field_simp
  refine ⟨h1, ?_⟩
  have hsε : 0 < s * ε := mul_pos hs hε
  have hsT : 0 < s * T := mul_pos hs hT
  have hcomp : IntervalIntegrable (fun t => F (s * t) / t) volume ε T := by
    have := ((hint (s * ε) (s * T) hsε hsT).comp_mul_left (c := s)).const_mul s
    rw [mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne'] at this
    refine this.congr ?_
    intro t _
    simp only [hpt, hg]
  have hsplit : (∫ t in ε..T, (F t - F (s * t)) / t) =
      (∫ t in ε..T, g t) - ∫ t in ε..T, F (s * t) / t := by
    rw [← intervalIntegral.integral_sub (hint ε T hε hT) hcomp]
    congr 1; ext t; simp only [hg]; ring
  rw [hsplit, h1]
  have a1 := intervalIntegral.integral_add_adjacent_intervals (hint ε (s * ε) hε hsε)
    (hint (s * ε) T hsε hT)
  have a2 := intervalIntegral.integral_add_adjacent_intervals (hint (s * ε) T hsε hT)
    (hint T (s * T) hT hsT)
  simp only [hg] at a1 a2 ⊢
  linarith
