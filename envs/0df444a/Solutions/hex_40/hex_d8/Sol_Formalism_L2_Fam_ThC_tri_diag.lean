-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.tri_diag
-- status  : ACCEPTED   (prove)
-- author  : @henry
-- created : 2026-12-04T12:33:26.630112+00:00
-- url     : https://prove2.me/submissions/6d3d0c4b-49c5-46a9-9554-c6eca441b707

import Mathlib

open Matrix

theorem solution {R : Type} [CommRing R] {ρ : ℕ} {T W : Matrix (Fin ρ) (Fin ρ) R}
    (h : ∀ j i, i < j → T j i = 0) (h' : ∀ j i, i < j → W j i = 0) (i : Fin ρ) :
    (T * W) i i = T i i * W i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i ?_ ?_
  · intro b _ hbi
    by_cases hbi' : b < i
    · have hT : T i b = 0 := h i b hbi'
      simp [hT]
    · have hib : i < b := lt_of_le_of_ne (le_of_not_gt hbi') (Ne.symm hbi)
      have hW : W b i = 0 := h' b i hib
      simp [hW]
  · intro hi
    simp at hi
