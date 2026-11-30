-- Prove2me | solution 1 for GlobalTheory.sum_perm_eq_zero_of_polarisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:00.523937+00:00
-- url     : https://prove2.me/submissions/f4b4899e-ac92-4cc1-ada2-bd30c2ea20a5

import Mathlib
import Definitions.hex_45.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentity
import Theorems.hex_b1.hex_34.Thm_GlobalTheory_sum_fibre_image_eq_zero_of_integer_polarisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (D : ℕ) (E : (Fin D → Fin D) → ℝ),
      (∀ n : Fin D → ℤ, ∑ a : Fin D → Fin D, (∏ j, (n (a j) : ℝ)) * E a = 0) →
        ∑ σ : Equiv.Perm (Fin D), E σ = 0 := by
  intro D E h
  rw [← sum_fibre_image_eq_zero_of_integer_polarisation D E h univ]
  refine Finset.sum_bij (fun σ _ => (σ : Fin D → Fin D)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm x, by simp⟩
  · intro σ _ τ _ hst
    exact Equiv.ext (fun x => congrFun hst x)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hs : Function.Surjective a := by
      intro x
      have : x ∈ univ.image a := by rw [ha]; exact Finset.mem_univ x
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp this
      exact ⟨j, hj⟩
    have hb : Function.Bijective a := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    exact ⟨Equiv.ofBijective a hb, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl
end GlobalTheory
