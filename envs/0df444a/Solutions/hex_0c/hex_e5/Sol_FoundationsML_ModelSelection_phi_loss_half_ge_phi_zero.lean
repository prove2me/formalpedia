-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_loss_half_ge_phi_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:54.04872+00:00
-- url     : https://prove2.me/submissions/53d30932-0605-4042-9d4f-f09d2e548730

import Mathlib

theorem solution (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (u : ℝ) :
    Φ 0 ≤ (1 / 2 : ℝ) * Φ (-u) + (1 - 1 / 2 : ℝ) * Φ u := by
  have h := hΦ.2 (Set.mem_univ (-u)) (Set.mem_univ u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (-u) + (1 - 1 / 2 : ℝ) • u = 0 := by
    simp only [smul_eq_mul]; ring
  rw [e] at h
  simpa only [smul_eq_mul] using h
