-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.approximation_factor_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:43:34.921253+00:00
-- url     : https://prove2.me/submissions/93fdb156-a98f-427d-80f3-f3883109c15c

import Mathlib

theorem solution (lam C α : ℝ) (hlam : 0 < lam) (hC1 : lam ≤ C) (hC2 : C ≤ α * lam)
    (n t : ℕ) (ht : (n : ℝ) ≤ (3 / 2 - α) * 2 ^ t) :
    C / α ≤ lam ∧ lam / (C / α) ≤ α ∧
      lam / (C / α) + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) < 3 / 2 := by
  have hα0 : 0 < α := by
    by_contra h; push Not at h
    have : α * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hlam.le
    linarith
  have hC : 0 < C := lt_of_lt_of_le hlam hC1
  have h1 : C / α ≤ lam := by rw [div_le_iff₀ hα0]; linarith
  have h2 : lam / (C / α) ≤ α := by
    rw [div_div_eq_mul_div, div_le_iff₀ hC]; nlinarith
  refine ⟨h1, h2, ?_⟩
  have hpos : (0 : ℝ) < 2 ^ t := by positivity
  have h3 : (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) < 3 / 2 - α := by
    rw [inv_pow, inv_mul_lt_iff₀ hpos]; nlinarith
  linarith
