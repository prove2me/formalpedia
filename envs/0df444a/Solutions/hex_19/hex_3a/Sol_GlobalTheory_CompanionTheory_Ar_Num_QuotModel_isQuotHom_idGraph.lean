-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isQuotHom_idGraph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:15.206302+00:00
-- url     : https://prove2.me/submissions/122024cb-75e0-4d5f-87a7-d9a4bb9aab5a

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_4b.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mem_idGraph
import Theorems.hex_ae.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isLatFamily_idGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {x : (Σ k, ι k) → Ω} {A A' B B' : (∀ k, ι k) → AddSubgroup V}
    (hA : IsLatFamily o x A) (hB : IsLatFamily o x B') (h1 : ∀ s, A' s ≤ A s)
    (h2 : ∀ s, B' s ≤ B s) (h3 : ∀ s, A s ≤ B s) (h4 : ∀ s, A' s ≤ B' s) :
    IsQuotHom o x A A' B B' (idGraph A B') := by
  refine ⟨isLatFamily_idGraph hA hB, fun s _ => ⟨fun v w h => ?_, fun v hv => ⟨v, ?_⟩,
    fun w => ?_, fun v hv => ?_⟩⟩
  · rw [mem_idGraph] at h
    exact ⟨h.1, by simpa using add_mem (h2 s h.2) (h3 s h.1)⟩
  · simp [mem_idGraph, hv]
  · simp [mem_idGraph]
  · simp [mem_idGraph, h1 s hv, h4 s hv]
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
