-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotExact_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:12.023127+00:00
-- url     : https://prove2.me/submissions/1e6ee05b-21b8-4b57-9def-338256e4e870

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_4b.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mem_idGraph
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isQuotHom_idGraph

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
theorem _root_.solution {x : (Σ k, ι k) → Ω} {A A' A'' : (∀ k, ι k) → AddSubgroup V}
    (hA : IsLatFamily o x A) (hA' : IsLatFamily o x A') (hA'' : IsLatFamily o x A'')
    (h1 : ∀ s, A' s ≤ A s) (h2 : ∀ s, A'' s ≤ A' s) : QuotExact o x A' A'' A A'' A A' := by
  refine ⟨_, _, isQuotHom_idGraph hA' hA'' h2 (fun s => (h2 s).trans (h1 s)) h1 fun _ => le_rfl,
    isQuotHom_idGraph hA hA' (fun s => (h2 s).trans (h1 s)) h1 (fun _ => le_rfl) h2,
    fun s _ => ⟨fun v h => ?_, fun c hc => ⟨c, ?_⟩, fun b => ?_⟩⟩
  · simpa using (mem_idGraph.1 h).2
  · simp [mem_idGraph, hc]
  · simp only [mem_idGraph, zero_sub, neg_mem_iff]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨b, h, by simp⟩
    · rintro ⟨a, ha, h⟩
      have : b ∈ A' s := by simpa using add_mem (h2 s h) ha
      exact ⟨h1 s this, this⟩
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
