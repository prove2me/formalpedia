-- Prove2me | solution 1 for LaborFisherCE.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-17T11:12:29.899395+00:00
-- url     : https://prove2.me/submissions/16858ad6-234a-49cc-9cc7-f25f855615a6

import Mathlib

theorem solution (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ) (hsum : ∑ ℓ, y ℓ = 0) (M : ℝ)
    (hMle : ∀ ℓ, y ℓ ≤ M) (hMat : ∃ ℓ, y ℓ = M) :
    ∑ ℓ, (y ℓ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) * M ^ 2 := by
  have hz : ∀ ℓ ∈ Finset.univ, 0 ≤ M - y ℓ := fun ℓ _ => sub_nonneg.mpr (hMle ℓ)
  have h1 : ∑ ℓ, (M - y ℓ) = (k : ℝ) * M := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have h2 : ∑ ℓ, (M - y ℓ) ^ 2 ≤ (∑ ℓ, (M - y ℓ)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg hz
  have h3 : ∑ ℓ, (M - y ℓ) ^ 2 = (k : ℝ) * M ^ 2 + ∑ ℓ, (y ℓ) ^ 2 := by
    have e : ∀ ℓ, (M - y ℓ) ^ 2 = M ^ 2 - 2 * M * y ℓ + (y ℓ) ^ 2 := fun ℓ => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp
  rw [h1, h3] at h2
  nlinarith [h2]
