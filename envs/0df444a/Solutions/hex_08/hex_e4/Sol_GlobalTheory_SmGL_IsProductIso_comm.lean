-- Prove2me | solution 1 for GlobalTheory.SmGL.IsProductIso.comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:45.905134+00:00
-- url     : https://prove2.me/submissions/16eef2f7-3bc4-4fe2-9cac-e84693046a9d

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory
open GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
variable {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}
namespace GlobalTheory.SmGL
namespace IsProductIso
theorem _root_.solution (hΨ : IsProductIso k Ψ) {r t : ℕ} {π₁ : Representation ℂ (GL (Fin r) k) V}
    {π₂ : Representation ℂ (GL (Fin t) k) W} (h₁ : HasFiniteLength π₁) (h₂ : HasFiniteLength π₂)
    (s₁ : IsSmooth π₁) (s₂ : IsSmooth π₂) :
    ∃ h h', clsGL (prod₂ π₁ π₂) h = clsGL (prod₂ π₂ π₁) h' := by
  obtain ⟨h, e⟩ := hΨ.2 r t V W π₁ π₂ h₁ h₂ s₁ s₂
  obtain ⟨h', e'⟩ := hΨ.2 t r W V π₂ π₁ h₂ h₁ s₂ s₁
  exact ⟨h, h', Ψ.injective (by rw [e, e', mul_comm])⟩
end IsProductIso
end GlobalTheory.SmGL
