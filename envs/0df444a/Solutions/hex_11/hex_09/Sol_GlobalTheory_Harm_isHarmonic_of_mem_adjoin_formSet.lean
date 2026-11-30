-- Prove2me | solution 1 for GlobalTheory.Harm.isHarmonic_of_mem_adjoin_formSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:06:10.038543+00:00
-- url     : https://prove2.me/submissions/fe209ae1-6cb2-4338-8124-1334a9439dc1

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_c5.hex_81.Thm_GlobalTheory_Harm_isHarmonic_of_mem_adjoin
import Theorems.hex_e8.hex_a2.Thm_GlobalTheory_Harm_isHarmonic_rowForm
import Theorems.hex_bf.hex_a7.Thm_GlobalTheory_Harm_cross_rowForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ] {ι ι' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution {ε : T → ι → κ → R} {φ : T → ι' → κ → R}
    (h : ∀ t c d, ε t c ⬝ᵥ φ t d = 0) {P : Poly R T p q κ}
    (hP : P ∈ Algebra.adjoin R (formSet ε φ)) : IsHarmonic P := by
  classical
  refine isHarmonic_of_mem_adjoin ?_ ?_ hP
  · rintro _ (⟨t, a, c, rfl⟩ | ⟨t, a, c, rfl⟩) <;> exact isHarmonic_rowForm _ _ _
  · rintro t a b _ (⟨t₁, a₁, c₁, rfl⟩ | ⟨t₁, a₁, c₁, rfl⟩) _ (⟨t₂, a₂, c₂, rfl⟩ | ⟨t₂, a₂, c₂, rfl⟩)
    · rw [xForm, xForm, cross_rowForm, if_neg (by simp)]
    · rw [xForm, yForm, cross_rowForm]
      split_ifs with e
      · obtain ⟨⟨rfl, -⟩, rfl, -⟩ := e
        rw [h, map_zero]
      · rfl
    · rw [yForm, xForm, cross_rowForm, if_neg (by simp)]
    · rw [yForm, yForm, cross_rowForm, if_neg (by simp)]
end GlobalTheory.Harm
