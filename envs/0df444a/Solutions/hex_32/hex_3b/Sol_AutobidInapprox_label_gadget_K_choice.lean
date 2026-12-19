-- Prove2me | solution 1 for AutobidInapprox.label_gadget_K_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:37.051997+00:00
-- url     : https://prove2.me/submissions/422d8fa1-b20d-44cd-8f4e-1cd0c1936c65

import Mathlib

noncomputable section

theorem solution (M σ K ε' : ℝ) (hM : 2 ≤ M) (hσ : 2 ≤ σ) (hε : 0 < ε')
    (hK : M * σ / ε' ≤ K) :
    M * σ / K ≤ ε' ∧ (M + σ) / K ≤ ε' := by
  have hMσ : 0 < M * σ := by positivity
  have hKpos : 0 < K := lt_of_lt_of_le (div_pos hMσ hε) hK
  have hK' : M * σ ≤ ε' * K := by
    rw [div_le_iff₀ hε] at hK; linarith
  have h1 : M * σ / K ≤ ε' := by rw [div_le_iff₀ hKpos]; linarith
  refine ⟨h1, ?_⟩
  have hsum : M + σ ≤ M * σ := by nlinarith
  exact (div_le_div_of_nonneg_right hsum hKpos.le).trans h1
