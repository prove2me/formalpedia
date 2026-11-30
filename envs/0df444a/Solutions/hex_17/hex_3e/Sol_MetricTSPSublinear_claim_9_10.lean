-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:12.231404+00:00
-- url     : https://prove2.me/submissions/f3dd8124-ffdc-425c-b57a-da0f1ccd0b33

import Mathlib

theorem solution (n a₀ ε Ustar U Δ dbar μH μhat q c K : ℝ)
    (hn : 1 ≤ n) (ha₀ : 0 ≤ a₀) (hε : 0 < ε) (hUs : 0 < Ustar) (hU : 0 < U)
    (hest : μH / 2 - (ε * Ustar / (16 * U)) * U ≤ μhat ∧ μhat ≤ μH)
    (hd : 0 ≤ dbar ∧ dbar ≤ Δ) (hΔ : Δ + 1 ≤ 2 * n ^ ((1 : ℝ) / 3))
    (hratio : U / (ε * Ustar) ≤ n ^ (a₀ / 10))
    (hq : 0 ≤ q ∧ q ≤ K * n ^ ((1 : ℝ) / 3 + a₀ / 5))
    (hc : 0 ≤ c ∧ c ≤ n ^ ((4 : ℝ) / 3 + 6 * a₀)) (hK : 0 ≤ K) :
    (μH / 2 - ε * Ustar / 16 ≤ μhat ∧ μhat ≤ μH) ∧
    (dbar + 1) / (ε * Ustar / (16 * U)) ^ 2 ≤ 512 * n ^ ((1 : ℝ) / 3 + a₀ / 5) ∧
    q * c ≤ K * n ^ ((5 : ℝ) / 3 + 7 * a₀) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hεU : 0 < ε * Ustar := mul_pos hε hUs
  refine ⟨⟨?_, hest.2⟩, ?_, ?_⟩
  · have h1 : (ε * Ustar / (16 * U)) * U = ε * Ustar / 16 := by field_simp
    linarith [hest.1, h1]
  · have hr0 : 0 ≤ U / (ε * Ustar) := by positivity
    have heq : (dbar + 1) / (ε * Ustar / (16 * U)) ^ 2
        = 256 * (dbar + 1) * (U / (ε * Ustar)) ^ 2 := by
      field_simp; ring
    have hsq : (U / (ε * Ustar)) ^ 2 ≤ n ^ (a₀ / 5) := by
      calc (U / (ε * Ustar)) ^ 2 ≤ (n ^ (a₀ / 10)) ^ 2 := pow_le_pow_left₀ hr0 hratio 2
        _ = n ^ (a₀ / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num; ring_nf
    have hsplit : n ^ ((1 : ℝ) / 3 + a₀ / 5) = n ^ ((1 : ℝ) / 3) * n ^ (a₀ / 5) :=
      Real.rpow_add hn0 _ _
    rw [heq, hsplit]
    have hA : dbar + 1 ≤ 2 * n ^ ((1 : ℝ) / 3) := by linarith [hd.2]
    have hpos1 : 0 ≤ dbar + 1 := by linarith [hd.1]
    have hpos2 : 0 ≤ n ^ (a₀ / 5) := by positivity
    calc 256 * (dbar + 1) * (U / (ε * Ustar)) ^ 2
        ≤ 256 * (2 * n ^ ((1 : ℝ) / 3)) * n ^ (a₀ / 5) := by
          apply mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      _ = 512 * (n ^ ((1 : ℝ) / 3) * n ^ (a₀ / 5)) := by ring
  · have hexp : n ^ ((1 : ℝ) / 3 + a₀ / 5) * n ^ ((4 : ℝ) / 3 + 6 * a₀)
        ≤ n ^ ((5 : ℝ) / 3 + 7 * a₀) := by
      rw [← Real.rpow_add hn0]
      apply Real.rpow_le_rpow_of_exponent_le hn
      linarith
    calc q * c ≤ (K * n ^ ((1 : ℝ) / 3 + a₀ / 5)) * n ^ ((4 : ℝ) / 3 + 6 * a₀) :=
          mul_le_mul hq.2 hc.2 hc.1 (by positivity)
      _ = K * (n ^ ((1 : ℝ) / 3 + a₀ / 5) * n ^ ((4 : ℝ) / 3 + 6 * a₀)) := by ring
      _ ≤ K * n ^ ((5 : ℝ) / 3 + 7 * a₀) := mul_le_mul_of_nonneg_left hexp hK
