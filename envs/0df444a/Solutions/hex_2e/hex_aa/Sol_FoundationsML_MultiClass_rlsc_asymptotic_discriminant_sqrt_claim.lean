-- Prove2me | solution 1 for FoundationsML.MultiClass.rlsc_asymptotic_discriminant_sqrt_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:01.125724+00:00
-- url     : https://prove2.me/submissions/906aa37d-cf8c-48db-ac3f-cb9432cb71ac

import Mathlib

theorem solution : ¬ (∀ p : ℝ, 0 < p → p < 1 → ∀ g : ℝ,
    let R : ℝ := (Real.sqrt p - Real.sqrt (1 - p)) / (Real.sqrt p + Real.sqrt (1 - p))
    p * (1 - R) ^ 2 + (1 - p) * ((-1) - R) ^ 2 ≤ p * (1 - g) ^ 2 + (1 - p) * ((-1) - g) ^ 2) := by
  intro H
  have h := H (1 / 4) (by norm_num) (by norm_num) (-1 / 2)
  simp only at h
  set a := Real.sqrt (1 / 4) with ha
  set b := Real.sqrt (1 - 1 / 4) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a ^ 2 = 1 / 4 := Real.sq_sqrt (by norm_num)
  have hb2 : b ^ 2 = 3 / 4 := by rw [hb, Real.sq_sqrt (by norm_num)]; norm_num
  set R := (a - b) / (a + b) with hR
  -- the conditional risk is `(f + 1/2)^2 + 3/4`
  have hφ : ∀ f : ℝ, 1 / 4 * (1 - f) ^ 2 + (1 - 1 / 4) * ((-1) - f) ^ 2 = (f + 1 / 2) ^ 2 + 3 / 4 := by
    intro f; ring
  rw [hφ, hφ] at h
  have hR0 : R + 1 / 2 = 0 := by nlinarith [sq_nonneg (R + 1 / 2)]
  have : 2 * (a - b) = -(a + b) := by
    have hab : 0 < a + b := by linarith
    have := hR0; rw [hR] at this
    field_simp at this; linarith
  have h3 : b = 3 * a := by linarith
  rw [h3] at hb2
  nlinarith
