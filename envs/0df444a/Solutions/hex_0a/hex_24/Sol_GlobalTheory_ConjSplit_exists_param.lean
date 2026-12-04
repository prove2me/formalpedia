-- Prove2me | solution 1 for GlobalTheory.ConjSplit.exists_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:44:51.479122+00:00
-- url     : https://prove2.me/submissions/8b77d78f-1414-43b9-893c-7d9f3e7a6bac

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_e2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugationStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmCurveHomOfPureTypeVectorStatement
import Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmEllipticCurveHomExistsPureTypeVectorStatement
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsConjSplitPointLatticeLinearMap
import Theorems.hex_2e.hex_6e.Thm_GlobalTheory_ConjSplit_spMap_symm_comp
import Theorems.hex_22.hex_f3.Thm_GlobalTheory_ConjSplit_spMap_cancel
import Theorems.hex_fe.hex_31.Thm_GlobalTheory_ConjSplit_pt_hom
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_94.Thm_GlobalTheory_T_exists_cmEndomorphism_comm_conjugation
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ConjSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ConjSplit
theorem _root_.solution (C : Curve H) (τ : ℂ ≃+* ℂ) (hτ : τ H.rt0 = H.rt0) (io : C.P.A.left ⟶ C.P.A.left)
    (h : IsGrpPullback C.P.A C.P.A (spMap (τ : ℂ →+* ℂ)) io) :
    ∃ f : ℂ → ℂ, (∀ z w, ∃ a, f (z + w) - (f z + f w) = wC H a) ∧
      (∀ z, ∃ a, f (wC H (0, 1) * z) - wC H (0, 1) * f z = wC H a) ∧
      (∀ z', ∃ z a, f z - z' = wC H a) ∧
      (∀ n s, C.ActsBy τ io n s → ∃ a, f (wC H s / n) - 1 / n = wC H a) ∧
      ∀ z, C.pt z ≫ io = spMap (τ : ℂ →+* ℂ) ≫ C.pt (f z) := by
  obtain ⟨W, -, hW, heq, hon, hc⟩ := GlobalTheory.T.exists_cmEndomorphism_comm_conjugation E H C
  have hc := hc τ hτ io h
  have hs := spMap_symm_comp τ
  have hs' := spMap_symm_comp τ.symm
  rw [RingEquiv.symm_symm] at hs'
  have ex : ∀ z, ∃ z', C.pt z ≫ io = spMap (τ : ℂ →+* ℂ) ≫ C.pt z' := by
    intro z
    obtain ⟨z', hz'⟩ := hon (spMap (τ.symm : ℂ →+* ℂ) ≫ C.pt z ≫ io) (by
      rw [Category.assoc, Category.assoc, h.1.w, ← Category.assoc (C.pt z), pt_hom, Category.id_comp, hs])
    exact ⟨z', by rw [hz', ← Category.assoc, hs', Category.id_comp]⟩
  choose f hf using ex
  refine ⟨f, fun z w => (heq _ _).1 (spMap_cancel τ ?_), fun z => (heq _ _).1 (spMap_cancel τ ?_), fun z' => ?_,
    fun n s hA => (heq _ _).1 (spMap_cancel τ ?_), hf⟩
  · let U : Over.mk ((𝟙_ (Over (Sp ℂ))).hom ≫ spMap (τ : ℂ →+* ℂ)) ⟶ 𝟙_ (Over (Sp ℂ)) :=
      Over.homMk (spMap (τ : ℂ →+* ℂ)) (by simp)
    have e := h.2 (𝟙_ _) (C.u.ex fun _ => C.c * z) (C.u.ex fun _ => C.c * w)
      (U ≫ C.u.ex fun _ => C.c * f z) (U ≫ C.u.ex fun _ => C.c * f w) (hf z).symm (hf w).symm
    rw [← MonObj.comp_mul, ← C.u.ex_add, ← C.u.ex_add] at e
    rw [← hf]
    have e1 : ((fun _ => C.c * z) + fun _ => C.c * w : Fin C.P.g → ℂ) = fun _ => C.c * (z + w) := by
      funext _; simp [mul_add]
    have e2 : ((fun _ => C.c * f z) + fun _ => C.c * f w : Fin C.P.g → ℂ) = fun _ => C.c * (f z + f w) := by
      funext _; simp [mul_add]
    rw [e1, e2] at e
    exact e.symm
  · rw [← hf, ← hW, ← hW, Category.assoc, hc, ← Category.assoc, hf, Category.assoc]
  · have w : (spMap (τ : ℂ →+* ℂ) ≫ C.pt z') ≫ C.P.A.hom = 𝟙 _ ≫ spMap (τ : ℂ →+* ℂ) := by
      rw [Category.assoc, pt_hom]; simp
    obtain ⟨z, hz⟩ := hon _ (h.1.lift_snd _ _ w)
    refine ⟨z, (heq _ _).1 (spMap_cancel τ ?_)⟩
    rw [← hf, hz, h.1.lift_fst]
  · have e := hA.2 (1, 0)
    have e1 : wC H (1, 0) = 1 := by simp [wC]
    rw [e1, _root_.mul_one] at e
    rw [← hf, e]
end GlobalTheory.ConjSplit
