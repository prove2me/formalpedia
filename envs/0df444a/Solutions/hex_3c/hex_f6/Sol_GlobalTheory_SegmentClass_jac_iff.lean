-- Prove2me | solution 1 for GlobalTheory.SegmentClass.jac_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:45:03.372267+00:00
-- url     : https://prove2.me/submissions/c73bfcd0-8789-4a00-b497-d11a3f3ad48a

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_58.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GrothendieckRingPolynomial
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_b6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskySegmentClassExistsForEveryPlacing
import Theorems.hex_b9.hex_09.Thm_GlobalTheory_SegmentClass_nonempty_piTensor_equiv
import Theorems.hex_38.hex_5e.Thm_GlobalTheory_SegmentClass_embeds_iff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_23.hex_b6.Thm_GlobalTheory_ProdSupport_nontrivial_piTensor
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_18.hex_14.Thm_GlobalTheory_SmGL_Model_evalOne_bijective
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_60.hex_52.Thm_GlobalTheory_SmGL_Placing_parInd_jac_placing
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open scoped TensorProduct
open GlobalTheory GlobalTheory.SegmentClass
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (h : GlobalTheory.Published.SegmentRepresentation)
include h
namespace GlobalTheory.SegmentClass
theorem _root_.solution (Δ : Segment k) (σ : IrrRep (GL (Fin Δ.d) k)) (hσ : σ.cl = Δ.start)
    (e : (Σ _ : Fin Δ.len, Fin Δ.d) ≃ Fin (Δ.len * Δ.d)) (π : IrrRep (GL (Fin (Δ.len * Δ.d)) k)) :
    Nonempty ((jac e π.ρ).Equiv (piTensor (segTerm σ.ρ Δ.len))) ↔ Nonempty (π.ρ.Equiv (segIrr h Δ).ρ) := by
  constructor
  · rintro ⟨ψ⟩
    obtain ⟨f, hf⟩ := (Model.evalOne_bijective e π.smooth (piTensor (segTerm σ.ρ Δ.len))).2
      ψ.toIntertwiningMap
    refine (embeds_iff h Δ σ hσ e π).1 ⟨f, ?_⟩
    haveI := π.irr
    refine (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right fun h0 => ?_
    haveI : Nontrivial (⨂[ℂ] _ : Fin Δ.len, σ.V) :=
      GlobalTheory.ProdSupport.nontrivial_piTensor _ fun _ => Model.nontrivial_of_isIrreducible σ.irr
    obtain ⟨y, hy⟩ := exists_ne (0 : ⨂[ℂ] _ : Fin Δ.len, σ.V)
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (ψ.symm y)
    have h1 : ψ (Submodule.Quotient.mk v) = (f v).1.1 1 :=
      (congrArg (fun F => F (Submodule.Quotient.mk v)) hf).symm
    rw [h0, hv] at h1
    exact hy ((ψ.apply_symm_apply y).symm.trans h1)
  · rintro ⟨ψ⟩
    obtain ⟨A⟩ := (Placing.parInd_jac_placing k (Fin Δ.len) (Fin (Δ.len * Δ.d)) (fun _ => Fin Δ.d) e
      (GlobalTheory.Published.consecBlocks Δ.len Δ.d) _).2 (segSub h Δ).toRepresentation
    obtain ⟨B⟩ := (segSub_spec h Δ).2.2
    obtain ⟨C⟩ := nonempty_piTensor_equiv Δ σ hσ
    exact ⟨(Exponents.jacEquiv e ψ).trans (A.trans (B.trans C))⟩
end GlobalTheory.SegmentClass
