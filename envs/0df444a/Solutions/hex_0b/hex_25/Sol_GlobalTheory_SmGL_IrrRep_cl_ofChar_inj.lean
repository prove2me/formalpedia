-- Prove2me | solution 1 for GlobalTheory.SmGL.IrrRep.cl_ofChar_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:02.554336+00:00
-- url     : https://prove2.me/submissions/22b3479b-57bc-4bee-8f58-eb86bfef1b2e

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_SmGL_jhMult_self
import Theorems.hex_4c.hex_45.Thm_GlobalTheory_SmGL_Model_jhMult_ofChar_ne
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
variable (G : Type) [Group G] [TopologicalSpace G]
attribute [instance] IrrRep.acg IrrRep.mod
variable {G} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL
namespace IrrRep
theorem _root_.solution [IsTopologicalGroup G] {χ ψ : G →* ℂˣ} (hχ : IsSmoothChar χ)
    (hψ : IsSmoothChar ψ) : (IrrRep.ofChar χ hχ).cl = (IrrRep.ofChar ψ hψ).cl ↔ χ = ψ := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  by_contra hne
  obtain ⟨φ⟩ := IrrRep.cl_eq_iff.1 h
  have h1 := Model.jhMult_ofChar_ne hne
  have h2 : jhMult (SmGL.ofChar χ) (SmGL.ofChar ψ) = jhMult (SmGL.ofChar ψ) (SmGL.ofChar ψ) :=
    jhMult_congr_left φ _
  rw [h2, jhMult_self (isIrreducible_ofChar ψ)] at h1
  exact one_ne_zero h1
end IrrRep
end GlobalTheory.SmGL
