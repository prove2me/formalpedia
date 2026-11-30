-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_8_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:46:39.337831+00:00
-- url     : https://prove2.me/submissions/817b0033-eea4-4e48-8ba6-f42f74f579ab

import Mathlib

theorem solution (n a a₀ U Δ T D c K K' : ℝ)
    (hn : 1 ≤ n) (ha : 0 ≤ a) (haa : a ≤ a₀)
    (hU : U ≤ n ^ (1 + a / 10)) (hΔ : n ^ ((1 : ℝ) / 3) ≤ Δ)
    (hT : T ≤ K * U / Δ) (hK : 0 ≤ K)
    (hD : 0 ≤ D ∧ D ≤ K' * n ^ ((1 : ℝ) / 3 + a / 10)) (hK' : 0 ≤ K')
    (hc : 0 ≤ c ∧ c ≤ n ^ (1 + 5 * a₀)) :
    T * c ≤ K * n ^ ((5 : ℝ) / 3 + 6 * a₀) ∧
    (1 + D) * c ≤ (1 + K') * n ^ ((4 : ℝ) / 3 + 6 * a₀) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : ∀ t : ℝ, 0 < n ^ t := fun t => Real.rpow_pos_of_pos hn0 t
  have hge1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ n ^ t := fun t ht => Real.one_le_rpow hn ht
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (hpos _) hΔ
  constructor
  · -- peeling phase
    have hT' : T ≤ K * n ^ ((2 : ℝ) / 3 + a / 10) := by
      have h1 : K * U / Δ ≤ K * n ^ (1 + a / 10) / n ^ ((1 : ℝ) / 3) := by
        rw [div_le_div_iff₀ hΔ0 (hpos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hU hK) hΔ (hpos _).le
          (mul_nonneg hK (hpos _).le)
      have h2 : n ^ (1 + a / 10) / n ^ ((1 : ℝ) / 3) = n ^ ((2 : ℝ) / 3 + a / 10) := by
        rw [← Real.rpow_sub hn0]; ring_nf
      calc T ≤ K * U / Δ := hT
        _ ≤ K * n ^ (1 + a / 10) / n ^ ((1 : ℝ) / 3) := h1
        _ = K * n ^ ((2 : ℝ) / 3 + a / 10) := by rw [mul_div_assoc, h2]
    have hexp : n ^ ((2 : ℝ) / 3 + a / 10) * n ^ (1 + 5 * a₀) ≤ n ^ ((5 : ℝ) / 3 + 6 * a₀) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    calc T * c ≤ (K * n ^ ((2 : ℝ) / 3 + a / 10)) * n ^ (1 + 5 * a₀) :=
          mul_le_mul hT' hc.2 hc.1 (mul_nonneg hK (hpos _).le)
      _ = K * (n ^ ((2 : ℝ) / 3 + a / 10) * n ^ (1 + 5 * a₀)) := by ring
      _ ≤ K * n ^ ((5 : ℝ) / 3 + 6 * a₀) := mul_le_mul_of_nonneg_left hexp hK
  · -- Claim 9.8
    have h1 : 1 + D ≤ (1 + K') * n ^ ((1 : ℝ) / 3 + a / 10) := by
      have := hge1 ((1 : ℝ) / 3 + a / 10) (by positivity)
      nlinarith [hD.2]
    have hexp : n ^ ((1 : ℝ) / 3 + a / 10) * n ^ (1 + 5 * a₀) ≤ n ^ ((4 : ℝ) / 3 + 6 * a₀) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    calc (1 + D) * c ≤ ((1 + K') * n ^ ((1 : ℝ) / 3 + a / 10)) * n ^ (1 + 5 * a₀) :=
          mul_le_mul h1 hc.2 hc.1 (by positivity)
      _ = (1 + K') * (n ^ ((1 : ℝ) / 3 + a / 10) * n ^ (1 + 5 * a₀)) := by ring
      _ ≤ (1 + K') * n ^ ((4 : ℝ) / 3 + 6 * a₀) := mul_le_mul_of_nonneg_left hexp (by linarith)
