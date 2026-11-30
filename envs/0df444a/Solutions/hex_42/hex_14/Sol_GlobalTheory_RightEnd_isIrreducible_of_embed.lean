-- Prove2me | solution 1 for GlobalTheory.RightEnd.isIrreducible_of_embed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:47:58.573048+00:00
-- url     : https://prove2.me/submissions/6cc36207-f658-4037-9d0c-08926f38ccd6

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.RightEnd
theorem _root_.solution {ρ : Representation ℂ G V} (M : Subrepresentation ρ) (hM : IsCoatom M)
    (F : V →ₗ[ℂ] V ⧸ M.toSubmodule) (hF : Function.Injective F)
    (hi : ∀ g v, F (ρ g v) = ρ.quotient M.toSubmodule (fun g _ hv => M.apply_mem_toSubmodule g hv) g (F v)) :
    ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) := ⟨M, ⊤, hM.1⟩
  refine ⟨fun U => ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  let T : Subrepresentation ρ := ⟨(U.toSubmodule.map F).comap M.toSubmodule.mkQ, by
    rintro g v ⟨u, hu, h⟩
    refine ⟨ρ g u, U.apply_mem_toSubmodule g hu, ?_⟩
    rw [hi, h]
    rfl⟩
  have hMT : M < T := by
    refine lt_of_le_of_ne (fun v hv => ?_) fun h => hU ?_
    · have hv' : M.toSubmodule.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).2 hv
      show M.toSubmodule.mkQ v ∈ U.toSubmodule.map F
      rw [hv']; exact zero_mem _
    · refine Subrepresentation.toSubmodule_injective (eq_bot_iff.2 fun u hu => ?_)
      obtain ⟨v, hv⟩ := M.toSubmodule.mkQ_surjective (F u)
      have h1 : v ∈ T.toSubmodule := ⟨u, hu, hv.symm⟩
      rw [← h] at h1
      have hv' : M.toSubmodule.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).2 h1
      exact (map_eq_zero_iff _ hF).1 (hv.symm.trans hv')
  have hT := hM.2 T hMT
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun v _ => ?_)
  obtain ⟨w, hw⟩ := M.toSubmodule.mkQ_surjective (F v)
  have h1 : w ∈ T.toSubmodule := by rw [hT]; trivial
  obtain ⟨u, hu, h⟩ := h1
  rw [hF (hw.symm.trans h.symm)]
  exact hu
end GlobalTheory.RightEnd
