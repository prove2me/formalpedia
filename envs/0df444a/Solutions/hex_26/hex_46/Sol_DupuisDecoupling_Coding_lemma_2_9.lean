-- Prove2me | solution 1 for DupuisDecoupling.Coding.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:24:01.020992+00:00
-- url     : https://prove2.me/submissions/5f164717-3529-42e1-8ec2-085f168ba7b0

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec

open Matrix
open scoped Kronecker

open DupuisDecoupling.Coding in
theorem solution {a b c : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) (M : Matrix c a ℂ) :
    op (((M ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) ∘ Prod.swap) = M * op (ψ ∘ Prod.swap) ∧
      op ((M ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) = op ψ * Mᵀ := by
  have key : ∀ (k : c) (j : b), ((M ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) (k, j) = ∑ i, M k i * ψ (i, j) := by
    intro k j
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  constructor
  · ext k j
    simp only [op, of_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk,
      mul_apply, key]
  · ext j k
    simp only [op, of_apply, mul_apply, transpose_apply, key]
    apply Finset.sum_congr rfl
    intro i _
    ring
