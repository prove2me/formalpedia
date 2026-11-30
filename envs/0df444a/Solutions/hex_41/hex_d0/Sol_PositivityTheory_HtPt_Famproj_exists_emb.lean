-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:44:17.170168+00:00
-- url     : https://prove2.me/submissions/5707695f-be04-415b-919c-220de858ca57

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution (E : Type) [Field E] [NumberField E] (F : IntermediateField ℚ ℂ)
    (hF : ∀ (τ : E →+* ℂ) (a : E), τ a ∈ F) {Ω : Type} [Field Ω] (j : F →+* Ω) (σ : E →+* Ω) :
    ∃ τ : E →+* ℂ, σ = j.comp (τ.codRestrict F (hF τ)) := by
  classical
  haveI : CharZero Ω := (RingHom.charZero_iff σ.injective).mp inferInstance
  let Φ : (E →+* ℂ) → (E →+* Ω) := fun τ => j.comp (τ.codRestrict F (hF τ))
  have hinj : Function.Injective Φ := by
    intro τ₁ τ₂ h
    ext a
    have h1 := RingHom.congr_fun h a
    have h2 := j.injective h1
    simpa using congrArg Subtype.val h2
  have hle : Fintype.card (E →+* Ω) ≤ Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (RingHom.equivRatAlgHom E Ω)]
    exact card_algHom_le_finrank ℚ E Ω
  have hcard : Fintype.card (E →+* ℂ) = Fintype.card (E →+* Ω) := by
    apply le_antisymm (Fintype.card_le_of_injective Φ hinj)
    rw [NumberField.Embeddings.card E ℂ]
    exact hle
  obtain ⟨τ, hτ⟩ := ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 σ
  exact ⟨τ, hτ.symm⟩
end PositivityTheory.HtPt.Famproj
