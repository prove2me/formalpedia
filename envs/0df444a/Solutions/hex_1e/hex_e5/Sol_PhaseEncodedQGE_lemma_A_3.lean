-- Prove2me | solution 1 for PhaseEncodedQGE.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T21:16:32.350013+00:00
-- url     : https://prove2.me/submissions/64b83822-c951-4382-b1e3-415c2e3711ce

import Mathlib
import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit

set_option autoImplicit false
open PhaseEncodedQGE Matrix

theorem solution (n : ℕ) (ϕ : Outcome n → ℂ) (i : Fin n) (x : Outcome n) :
    (site (pauli .Y) i *ᵥ ϕ) x = -Complex.I * (spin x i : ℂ) * ϕ (flip x i) := by
  simp only [mulVec, dotProduct, site, Matrix.of_apply]
  rw [Finset.sum_eq_single (flip x i)]
  · have hagree : ∀ j, j ≠ i → x j = flip x i j := by
      intro j hj; simp [PhaseEncodedQGE.flip, Function.update_of_ne hj]
    rw [if_pos hagree]
    simp only [PhaseEncodedQGE.flip, Function.update_self, pauli, QAlgorithms.pauliY, Matrix.of_apply, spin]
    cases x i <;> simp
  · intro y _ hy
    by_cases hag : ∀ j, j ≠ i → x j = y j
    · have hyi : y i = x i := by
        by_contra hne
        apply hy
        funext j
        by_cases hj : j = i
        · subst hj; simp only [PhaseEncodedQGE.flip, Function.update_self]
          cases hx : x j <;> cases hy' : y j <;> simp_all
        · simp [PhaseEncodedQGE.flip, Function.update_of_ne hj, hag j hj]
      simp [pauli, QAlgorithms.pauliY, hyi]
    · rw [if_neg hag]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
