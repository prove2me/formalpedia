-- Prove2me | solution 1 for DupuisDecoupling.Coding.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:25:41.872676+00:00
-- url     : https://prove2.me/submissions/57811ee1-fbbc-4dd8-8ff5-a3425170c242

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec

open Matrix
open scoped Kronecker

open DupuisDecoupling.Coding in
theorem solution {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b]
    [DecidableEq c] (ψ : a × b → ℂ) (ϕ : a × c → ℂ) :
    ((op ψ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ ϕ) =
      fun p : b × c => ((op ϕ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) (p.2, p.1) := by
  have key : ∀ {x y : Type} [Fintype x] [DecidableEq x] (χ : a × y → ℂ) (η : a × x → ℂ)
      (j : y) (k : x), ((op χ ⊗ₖ (1 : Matrix x x ℂ)) *ᵥ η) (j, k) = ∑ i, χ (i, j) * η (i, k) := by
    intro x y _ _ χ η j k
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply, op, of_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  funext p
  obtain ⟨j, k⟩ := p
  rw [key, key]
  apply Finset.sum_congr rfl
  intro i _
  ring
