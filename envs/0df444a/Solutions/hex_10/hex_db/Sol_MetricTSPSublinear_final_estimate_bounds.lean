-- Prove2me | solution 1 for MetricTSPSublinear.final_estimate_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:38:01.932046+00:00
-- url     : https://prove2.me/submissions/218afc05-cdf6-4b83-9fde-5b1adcc6922a

import Mathlib

theorem solution (SK A τ Ahat τhat ε Mhat M K : ℝ) (hε : 0 ≤ ε) (hε40 : ε ≤ 1 / 40)
    (hA : |Ahat - A| ≤ ε * Mhat) (hτ1 : τ / 2 - ε * Mhat ≤ τhat) (hτ2 : τhat ≤ τ)
    (hL0 : 0 ≤ SK + A - τ) (hLK : SK + A - τ ≤ K) :
    0 ≤ max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ∧
    max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ≤ SK + A - τ ∧
    max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ≤ K ∧
    SK + A - 2 * τ - 4 * ε * Mhat ≤ max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ∧
    (0 ≤ M → M ≤ Mhat → Mhat ≤ (1 + ε / 4) * M → 3 * M / 4 ≤ SK + A - 2 * τ →
      (1 + ε) / 2 * Mhat ≤ max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat)) := by
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  have hup : SK + Ahat - 2 * τhat - 3 * ε * Mhat ≤ SK + A - τ := by linarith
  have hlow : SK + A - 2 * τ - 4 * ε * Mhat ≤ SK + Ahat - 2 * τhat - 3 * ε * Mhat := by linarith
  have hmax : max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ≤ SK + A - τ := max_le hL0 hup
  refine ⟨le_max_left _ _, hmax, hmax.trans hLK, hlow.trans (le_max_right _ _), ?_⟩
  intro hM hMM hMM' hLτ
  have hMh : 0 ≤ Mhat := hM.trans hMM
  -- (1+ε/4) * (3M/4 - 4εMhat - (1+ε)Mhat/2) ≥ 0
  have key : (1 + ε) / 2 * Mhat ≤ 3 * M / 4 - 4 * ε * Mhat := by
    have h1 : 3 * Mhat / 4 ≤ (1 + ε / 4) * (3 * M / 4) := by nlinarith
    have hc : (1 + ε / 4) * (4 * ε + (1 + ε) / 2) ≤ 3 / 4 := by nlinarith
    have h2 : (1 + ε / 4) * ((1 + ε) / 2 * Mhat + 4 * ε * Mhat) ≤ (1 + ε / 4) * (3 * M / 4) := by
      have : (1 + ε / 4) * ((1 + ε) / 2 * Mhat + 4 * ε * Mhat) =
          ((1 + ε / 4) * (4 * ε + (1 + ε) / 2)) * Mhat := by ring
      rw [this]
      calc ((1 + ε / 4) * (4 * ε + (1 + ε) / 2)) * Mhat ≤ 3 / 4 * Mhat :=
            mul_le_mul_of_nonneg_right hc hMh
        _ = 3 * Mhat / 4 := by ring
        _ ≤ _ := h1
    have hpos : 0 < 1 + ε / 4 := by linarith
    have := le_of_mul_le_mul_left h2 hpos
    linarith
  calc (1 + ε) / 2 * Mhat ≤ 3 * M / 4 - 4 * ε * Mhat := key
    _ ≤ SK + A - 2 * τ - 4 * ε * Mhat := by linarith
    _ ≤ _ := hlow.trans (le_max_right _ _)
