-- Prove2me | solution 1 for AutobidInapprox.thm49_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:24:13.012514+00:00
-- url     : https://prove2.me/submissions/6579ddf9-f0fe-4a96-bb2b-3c50a48cf42e

import Mathlib

theorem solution (ε c s : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) (hcε : c * ε ≤ 1)
    (hs : 1 + c * s = (1 + ε) / (1 - ε ^ 2)) :
    s = ε / (c * (1 - ε)) ∧
      1 ≤ (1 + s) * (1 + ε) - (1 + ε) / (1 / ε) ∧
      (1 + s) * (1 + ε) - (1 + ε) / (1 / ε) - 1 + 2 * ε ≤ 2 * ε / (c * (1 - ε)) + 2 * ε := by
  have h1e : 0 < 1 - ε := by linarith
  have h1e2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hfrac : (1 + ε) / (1 - ε ^ 2) = 1 / (1 - ε) := by
    rw [div_eq_div_iff h1e2.ne' h1e.ne']; ring
  have hcs : c * s = ε / (1 - ε) := by
    rw [hfrac] at hs
    have : c * s = 1 / (1 - ε) - 1 := by linarith
    rw [this]; field_simp; ring
  have hs' : s = ε / (c * (1 - ε)) := by
    field_simp
    have := hcs
    field_simp at this
    linarith
  have hM : (1 + ε) / (1 / ε) = (1 + ε) * ε := by field_simp
  have hcprime : (1 + s) * (1 + ε) - (1 + ε) / (1 / ε) = 1 + s * (1 + ε) - ε ^ 2 := by
    rw [hM]; ring
  have hs0 : 0 < s := by rw [hs']; positivity
  -- s ≥ ε (since c(1-ε) ≤ c ε ... use c ε ≤ 1 ⇒ s = ε/(c(1-ε)) ≥ ε^2 / (1-ε) ≥ ε^2)
  have hsε : ε ^ 2 ≤ s * (1 + ε) := by
    have hcs1 : ε * (c * ε) ≤ ε := by nlinarith
    -- c * s * (1 - ε) = ε, so s * (1-ε) = ε / c ≥ ε^2
    have hkey : c * (s * (1 - ε)) = ε := by
      rw [← mul_assoc, hcs]; field_simp
    have : ε ^ 2 ≤ s * (1 - ε) := by
      by_contra hneg
      push_neg at hneg
      have : c * (s * (1 - ε)) < c * ε ^ 2 := mul_lt_mul_of_pos_left hneg hc
      nlinarith
    nlinarith
  refine ⟨hs', ?_, ?_⟩
  · rw [hcprime]; linarith
  · rw [hcprime]
    have hb : s * (1 + ε) ≤ 2 * ε / (c * (1 - ε)) := by
      rw [hs', div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    nlinarith [sq_nonneg ε]
