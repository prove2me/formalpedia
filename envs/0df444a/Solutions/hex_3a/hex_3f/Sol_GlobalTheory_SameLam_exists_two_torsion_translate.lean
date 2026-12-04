-- Prove2me | solution 1 for GlobalTheory.SameLam.exists_two_torsion_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:34.452578+00:00
-- url     : https://prove2.me/submissions/6cf60634-7572-4d04-8b9e-a6866ec18e2a

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundle
import Theorems.hex_16.hex_82.Thm_GlobalTheory_SameLam_pull_inv_cls
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_3c.hex_22.Thm_GlobalTheory_CechPic_lam_mul_left
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_CechPic_lam_pow_left
import Theorems.hex_a5.hex_5d.Thm_GlobalTheory_CechPic_lam_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_8e.hex_9e.Thm_GlobalTheory_Moduli_cube_of_isLB
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_73.hex_fe.Thm_GlobalTheory_PrimitiveOverField_eq_one_of_lam_eq_zero
import Theorems.hex_f1.hex_70.Thm_GlobalTheory_PrimitiveOverField_exists_point_translate
import Theorems.hex_77.hex_41.Thm_GlobalTheory_PrimitiveOverField_lam_const
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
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
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SameLam
open GlobalTheory.CechPic GlobalTheory.PrimitiveOverField
namespace GlobalTheory.SameLam
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [IsAlgClosed K] (P P' : Out.PolAV (Sp K)) (e : P'.A ≅ P.A), IsMonHom e.hom → LamIs P'.A P'.L P.A (abelian₂ P.A P.L) e.hom.left → ∃ t : 𝟙_ (Over (Sp K)) ⟶ P.A, t ^ 2 = 1 ∧ LBIso P'.L (P.L.pull (e.hom ≫ ((toUnit P.A ≫ t) * 𝟙 P.A)).left) := by
  intro hLaws K _ _ P P' e he hLam
  obtain ⟨φ₂, hsq, hiso⟩ := hLam
  have hw : φ₂ ≫ (P.A ⊗ P.A).hom = (P'.A ⊗ P'.A).hom := by
    rw [← Over.w (fst P.A P.A), ← Category.assoc, hsq.1, Category.assoc, Over.w e.hom,
      Over.w (fst P'.A P'.A)]
  have hf : Over.homMk φ₂ hw ≫ fst P.A P.A = fst P'.A P'.A ≫ e.hom := by
    apply Over.OverMorphism.ext
    simpa using hsq.1
  have hs : Over.homMk φ₂ hw ≫ snd P.A P.A = snd P'.A P'.A ≫ e.hom := by
    apply Over.OverMorphism.ext
    simpa using hsq.2
  have hcube : ∀ Q : Out.PolAV (Sp K), (abelian₂ Q.A Q.L).IsLB := fun Q => LB.isLB_linComb Q.isLB _ _
  have hLc : ∀ Q : Out.PolAV (Sp K),
      cls _ (hcube Q) = lam (cls Q.L Q.isLB) (fst Q.A Q.A) (snd Q.A Q.A) :=
    fun Q => cls_cube_two Q.isLB _ _ (hcube Q)
  have hcls := (cls_eq_iff (hcube P') (pull_isLB (hcube P) φ₂)).2 hiso
  rw [cls_pull (hcube P), hLc P', hLc P] at hcls
  have hA : lam (cls P'.L P'.isLB) (fst P'.A P'.A) (snd P'.A P'.A) =
      lam (cls P.L P.isLB) (fst P'.A P'.A ≫ e.hom) (snd P'.A P'.A ≫ e.hom) := by
    rw [hcls, ← hf, ← hs]
    exact pull_lam (Over.homMk φ₂ hw) _ _ _
  have hB : lam (pull e.inv.left (cls P'.L P'.isLB)) (fst P.A P.A) (snd P.A P.A) =
      lam (cls P.L P.isLB) (fst P.A P.A) (snd P.A P.A) := by
    have h1 := congrArg (pull (lift (fst P.A P.A ≫ e.inv) (snd P.A P.A ≫ e.inv)).left) hA
    rw [pull_lam, pull_lam] at h1
    simp only [lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] at h1
    rw [lam_pull e.inv]
    exact h1
  have hO : (GlobalTheory.CechPic.tens (P'.L.pull e.inv.left) (GlobalTheory.CechPic.dual P.L)).IsLB :=
    isLB_tens (pull_isLB P'.isLB _) (isLB_dual P.isLB)
  have hOc : cls _ hO = pull e.inv.left (cls P'.L P'.isLB) + -cls P.L P.isLB := by
    rw [cls_tens (pull_isLB P'.isLB _) (isLB_dual P.isLB), cls_pull P'.isLB, cls_dual P.isLB]
  have hLO : (abelian₂ P.A (GlobalTheory.CechPic.tens (P'.L.pull e.inv.left) (GlobalTheory.CechPic.dual P.L))).IsLB :=
    LB.isLB_linComb hO _ _
  have hz : cls _ hLO = 0 := by
    refine (cls_cube_two hO _ _ hLO).trans ?_
    rw [hOc]
    refine Eq.trans ?_ (sub_eq_zero.2 hB)
    simp only [lam, map_add, map_neg]
    abel
  obtain ⟨u, hu⟩ := (cls_eq_zero_iff hLO).1 hz
  obtain ⟨y, hy⟩ := GlobalTheory.PrimitiveOverField.exists_point_translate hLaws K P _ hO ⟨u, hu⟩
  have hyc := (cls_eq_iff hO (LB.isLB_linComb P.isLB _ _)).2 hy
  rw [hOc, cls_linComb P.isLB] at hyc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    pull_id] at hyc
  have hd : pull e.inv.left (cls P'.L P'.isLB) =
      pull (toUnit P.A ≫ y * 𝟙 P.A).left (cls P.L P.isLB) := add_right_cancel hyc
  have hc' : cls P'.L P'.isLB = pull (e.hom ≫ (toUnit P.A ≫ y * 𝟙 P.A)).left (cls P.L P.isLB) := by
    rw [Over.comp_left, pull_comp, ← hd, ← pull_comp, ← Over.comp_left, e.hom_inv_id, Over.id_left,
      pull_id]
  refine ⟨y, ?_, (cls_eq_iff P'.isLB (pull_isLB P.isLB _)).1 (by rw [cls_pull P.isLB]; exact hc')⟩
  have hTh : ∃ t : LB.Gen (Theta P.A P.L), t.IsGen := GlobalTheory.Moduli.cube_of_isLB _ P P.L P.isLB
  have hsymA := pull_inv_cls P.isLB P.sym
  have hsymA' := pull_inv_cls P'.isLB P'.sym
  have hdι : pull (GrpObj.inv : P.A ⟶ P.A).left (pull e.inv.left (cls P'.L P'.isLB)) =
      pull e.inv.left (cls P'.L P'.isLB) := by
    rw [← pull_comp, ← Over.comp_left, GrpObj.inv_hom, Over.comp_left, pull_comp, hsymA']
  rw [hd] at hdι
  have hlc := GlobalTheory.PrimitiveOverField.lam_const (B := P.A) (cls P.L P.isLB) y (𝟙 P.A)
  rw [Over.id_left, pull_id] at hlc
  have hpa : pull (GrpObj.inv : P.A ⟶ P.A).left (lam (cls P.L P.isLB) (toUnit P.A ≫ y) (𝟙 P.A)) =
      lam (cls P.L P.isLB) (toUnit P.A ≫ y) (𝟙 P.A) := by
    rw [hlc, map_sub, hdι, hsymA]
  rw [pull_lam, ← Category.assoc, toUnit_unique (GrpObj.inv ≫ toUnit P.A) (toUnit P.A),
    Category.comp_id] at hpa
  have hneg : lam (cls P.L P.isLB) (toUnit P.A ≫ y) GrpObj.inv =
      -lam (cls P.L P.isLB) (toUnit P.A ≫ y) (𝟙 P.A) := by
    rw [lam_comm, lam_comm _ _ (𝟙 P.A), eq_neg_iff_add_eq_zero, ← lam_mul_left P.isLB hTh,
      GrpObj.inv_eq_inv, inv_mul_cancel, lam_one_left]
  have h2a : lam (cls P.L P.isLB) (toUnit P.A ≫ y ^ 2) (𝟙 P.A) = 0 := by
    rw [MonObj.comp_pow, lam_pow_left P.isLB hTh, two_nsmul]
    nth_rewrite 1 [← hpa]
    rw [hneg, neg_add_cancel]
  exact GlobalTheory.PrimitiveOverField.eq_one_of_lam_eq_zero P.isLB P.ktriv _ h2a
end GlobalTheory.SameLam
