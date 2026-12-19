-- Prove2me | solution 1 for AutobidInapprox.label_gadget_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:32:03.75974+00:00
-- url     : https://prove2.me/submissions/19bcba5e-235c-4613-b869-9c66b2c35f96

import Mathlib

noncomputable section

theorem solution (σ M K η mu mbar : ℝ) (hσ : 0 ≤ σ) (hM : 1 ≤ M) (hK : 0 < K)
    (hη : 0 < η) :
    (η * (M * σ + K) = η * (σ * mu + K * mu) →
      mu = (M * σ + K) / (σ + K) ∧ mu ≤ 1 + M * σ / K) ∧
    (K * mbar ≤ M + σ + K → mbar ≤ 1 + (M + σ) / K) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : M * σ + K = (σ + K) * mu := by
      have := mul_left_cancel₀ hη.ne' h; linarith
    have hsK : 0 < σ + K := by linarith
    have hmu : mu = (M * σ + K) / (σ + K) := by
      rw [eq_div_iff hsK.ne']; linarith
    refine ⟨hmu, ?_⟩
    rw [hmu, div_le_iff₀ hsK]
    have : 1 + M * σ / K = (K + M * σ) / K := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hK]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ M) hσ) hσ]
  · have : 1 + (M + σ) / K = (K + (M + σ)) / K := by field_simp
    rw [this, le_div_iff₀ hK]
    linarith
