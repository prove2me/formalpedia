-- Prove2me | solution 1 for GlobalTheory.ThetaExtend.exists_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:14.554869+00:00
-- url     : https://prove2.me/submissions/d96d19d9-3b42-40d5-b95c-2a927f7ad002

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_7b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticTorsionSystemIsGeometricBasis
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_8a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeHomExtendsDedekindOfIsGrpPullbackAl
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Theorems.hex_e6.hex_4c.Thm_GlobalTheory_ThetaExtend_pic_local
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_ThetaExtend_lam_push
import Theorems.hex_08.hex_15.Thm_GlobalTheory_ThetaExtend_kTriv_of_lam
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ThetaExtend_eq_zero_of_generic
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_ThetaExtend_exists_lift
import Theorems.hex_71.hex_a0.Thm_GlobalTheory_ThetaExtend_exists_extension
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_bf.hex_89.Thm_GlobalTheory_TripleProd_pull_eq_zero_of_range
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_77.hex_45.Thm_GlobalTheory_relAmple_finite_pow_iso
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.ThetaObjPull
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
  {A : Over (Sp V)} [GrpObj A]
namespace GlobalTheory.ThetaExtend
theorem _root_.solution (hL : Out.Laws) (hA : IsAbelianScheme A) (Q : Out.PolAV (Sp K)) {ψ : Q.A.left ⟶ A.left}
    (gp : IsGrpPullback Q.A A (spMap (algebraMap V K)) ψ) {P : LB (A ⊗ A).left} (hP : P.IsLB)
    (rel : ∀ (T : Over (Sp K)) (x y : T ⟶ Q.A),
      pull (lift (pushHom gp T x) (pushHom gp T y)).left (cls P hP) = lam (cls Q.L Q.isLB) x y)
    (ha : Out.RelAmple A (P.pull (lift (𝟙 A) (𝟙 A)).left))
    (hk : ∀ (T : Over (Sp V)) (x : T ⟶ A),
      (∃ t : (P.pull (lift (snd A T ≫ x) (fst A T)).left).Gen, t.IsGen) → x = 1) :
    ∃ L : LB A.left, L.IsLB ∧ Out.Rigidified A L ∧ Out.Sym A L ∧ Out.RelAmple A L ∧ Out.KTriv A L ∧
      LBIso Q.L (L.pull ψ) := by
  have := hA.comm
  obtain ⟨L, h, e⟩ := exists_extension hL hA gp.1 (cls Q.L Q.isLB)
  have push : ∀ (T : Over (Sp K)) (x : T ⟶ Q.A),
      pull (pushHom gp T x).left (cls L h) = pull x.left (cls Q.L Q.isLB) := fun T x => by
    rw [← e, ← pull_comp]; rfl
  have e₁ : cls P hP = lam (cls L h) (fst A A) (snd A A) := by
    obtain ⟨T, ρ, hρ, H⟩ := exists_lift gp (A ⊗ A)
    obtain ⟨x, hx⟩ := hρ (fst A A)
    obtain ⟨y, hy⟩ := hρ (snd A A)
    refine sub_eq_zero.1 (eq_zero_of_generic hL K (AbelianSchemeGerms.isAbelianScheme_tensor _ _ hA hA) _ (H _ ?_))
    have r := rel T x y
    rw [← e, lam_push gp, hx, hy, ← comp_lift, lift_fst_snd, Category.comp_id] at r
    rw [map_sub, pull_lam, r, sub_self]
  obtain ⟨T, ρ, hρ, H⟩ := exists_lift gp A
  obtain ⟨z, hz⟩ := hρ (𝟙 A)
  rw [Category.comp_id] at hz
  subst hz
  have e₂ : pull (GrpObj.inv : A ⟶ A).left (cls L h) = cls L h := by
    refine sub_eq_zero.1 (eq_zero_of_generic hL K hA _ (H _ ?_))
    obtain ⟨U, hU, t⟩ := Q.sym (IsLocalRing.closedPoint K)
    have t₁ := (cls_eq_zero_iff (LB.isLB_linComb Q.isLB _ _)).2 t
    rw [cls_linComb Q.isLB, Fin.sum_univ_two] at t₁
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pull_comp, one_smul, neg_smul, ← sub_eq_add_neg,
      ← map_sub] at t₁
    have t₂ := pull_eq_zero_of_range t₁ z.left fun y =>
      (IsLocalRing.specializes_closedPoint (Q.A.hom (z.left y))).mem_open U.isOpen hU
    rw [map_sub, ← pull_comp, ← Over.comp_left, ← Hom.inv_def, ← push, ← push, map_inv, Hom.inv_def] at t₂
    rw [map_sub, ← pull_comp, ← Over.comp_left, t₂]
  have e₃ : pull (lift (𝟙 A) (𝟙 A)).left (cls P hP) = 2 • cls L h := by
    refine sub_eq_zero.1 (eq_zero_of_generic hL K hA _ (H _ ?_))
    have t₁ := (cls_eq_zero_iff (LB.isLB_linComb Q.isLB _ _)).2 (hL.mulPull _ Q 2)
    rw [cls_linComb Q.isLB, Fin.sum_univ_two] at t₁
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul, pull_id] at t₁
    have t₂ := congrArg (pull z.left) t₁
    rw [map_add, map_neg, map_zsmul, map_zero, ← pull_comp, ← Over.comp_left, MonObj.comp_pow, Category.comp_id,
      pow_two z, add_neg_eq_zero] at t₂
    have t₃ : pull (1 : T ⟶ Q.A).left (cls Q.L Q.isLB) = 0 := by
      rw [Hom.one_def, Over.comp_left, pull_comp, pic_local (R := K) (pull η[Q.A].left _), map_zero]
    rw [map_sub, ← pull_comp, ← Over.comp_left, comp_lift, Category.comp_id, rel, map_nsmul, push, lam, ← t₂, t₃]
    have key : ∀ a : Pic T.left, (4 : ℤ) • a - a - a + 0 - 2 • a = 0 := fun a => by abel
    rw [show (((2 : ℕ) : ℤ) ^ 2) = 4 by norm_num]
    exact key _
  refine ⟨L, h, (cls_eq_zero_iff (pull_isLB h _)).1 (pic_local _), fun s => ⟨⊤, trivial, ?_⟩, ?_,
    kTriv_of_lam h hP e₁ hk, (cls_eq_iff Q.isLB (pull_isLB h ψ)).1 e.symm⟩
  · refine (cls_eq_zero_iff (LB.isLB_linComb h _ _)).1 ?_
    rw [cls_linComb h, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pull_comp, e₂, one_smul, neg_smul, add_neg_cancel]
  · have f : IsFinite (𝟙 A : A ⟶ A).left := by rw [Over.id_left]; infer_instance
    refine (relAmple_finite_pow_iso _ A A (𝟙 _) L 2 two_pos hA hA h f).2.1.1
      ((relAmple_finite_pow_iso _ A A (𝟙 _) _ 2 two_pos hA hA (pull_isLB hP _) f).2.2.2 _ (isLB_lbPow h 2) ?_ ha)
    exact (cls_eq_iff (pull_isLB hP _) (isLB_lbPow h 2)).1 (e₃.trans (cls_lbPow h 2 _).symm)
end GlobalTheory.ThetaExtend
