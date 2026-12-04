-- Prove2me | solution 1 for GlobalTheory.KeyFam.SameLam.potKnown_of_lamIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:22:01.650652+00:00
-- url     : https://prove2.me/submissions/f8f93c2d-4aaf-44a8-844c-424d576a7d89

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslateStatement
import Definitions.hex_82.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
import Theorems.hex_8b.hex_3d.Thm_GlobalTheory_KeyFam_SameLam_exists_isProd
import Theorems.hex_f6.hex_01.Thm_GlobalTheory_KeyFam_SameLam_IsProd_unique
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_0e.hex_88.Thm_GlobalTheory_KeyFam_SameLam_exists_finset_point
import Theorems.hex_37.hex_56.Thm_GlobalTheory_KeyFam_SameLam_known_of_point
import Theorems.hex_43.hex_9b.Thm_GlobalTheory_KeyFam_SameLam_epi_spMap
import Theorems.hex_84.hex_cc.Thm_GlobalTheory_KeyFam_SameLam_exists_point
import Theorems.hex_94.hex_4f.Thm_GlobalTheory_KeyFam_SameLam_lbIso_pull_both
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_a0.hex_fd.Thm_GlobalTheory_lbIso_descends_to_subfield_containing_finset
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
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
open GlobalTheory GlobalTheory.KeyFam GlobalTheory.KeyFam.SameLam
open GlobalTheory.ZM.SiegPull
namespace GlobalTheory.KeyFam.SameLam
theorem _root_.solution : Out.Laws → ThetaUnifAV → ∀ (K : Type) [Field K] [NumberField K] (y : KeyIn K) (P : Out.PolAV (Sp K)) (e : P.A ≅ y.P.A), IsMonHom e.hom → LamIs P.A P.L y.P.A (abelian₂ y.P.A y.P.L) e.hom.left → Known K y → PotKnown K P := by
  intro hL hT K _ _ y P e he hl hk
  let Ω := AlgebraicClosure K
  obtain ⟨p, X, ψ, w, hp, h₂, hψ, hw, hi⟩ := exists_point hL (algebraMap K Ω) y.P P e hl
  haveI := y.P.isAb.smooth
  haveI := P.isAb.proper
  obtain ⟨K₁, p₁, hp₁, _⟩ : ∃ (K₁ : IntermediateField K Ω) (p₁ : Sp K₁ ⟶ y.P.A.left),
      spMap (algebraMap K₁ Ω) ≫ p₁ = p ∧ FiniteDimensional K K₁ := by
    obtain ⟨s, p₁, hp₁⟩ := exists_finset_point y.P.A.hom p hp
    exact ⟨_, p₁, hp₁, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x⟩
  haveI := epi_spMap (algebraMap K₁ Ω)
  have c₁ : spMap (algebraMap K Ω) = spMap (algebraMap K₁ Ω) ≫ spMap (algebraMap K K₁) :=
    spMap_comp (algebraMap K K₁) (algebraMap K₁ Ω)
  have q₁ : p₁ ≫ y.P.A.hom = spMap (algebraMap K K₁) := by
    rw [← cancel_epi (spMap (algebraMap K₁ Ω)), ← Category.assoc, hp₁, hp, c₁]
  have r₁ : IsProd y.P.A p₁ p₁ (spMap (algebraMap K K₁) ≫ eSec y.P.A) := by
    obtain ⟨u, hu⟩ := exists_isProd p₁ p₁ rfl
    rwa [(cancel_epi (spMap (algebraMap K₁ Ω))).1 (((hu.comp _).unique h₂ hp₁ hp₁).trans
      (by rw [c₁, Category.assoc]) : _ ≫ u = _ ≫ spMap (algebraMap K K₁) ≫ eSec y.P.A)] at hu
  let X₁ : Over (Sp K₁) := Over.mk (pullback.snd P.A.hom (spMap (algebraMap K K₁)))
  let ψ₁ : X₁.left ⟶ P.A.left := pullback.fst _ _
  have hψ₁ : IsPullback ψ₁ X₁.hom P.A.hom (spMap (algebraMap K K₁)) := IsPullback.of_hasPullback _ _
  obtain ⟨w₁, hw₁⟩ := exists_isProd (X₁.hom ≫ p₁) (ψ₁ ≫ e.hom.left)
    (by rw [Category.assoc, q₁, Category.assoc, Over.w e.hom, hψ₁.w])
  let π : X.left ⟶ X₁.left := hψ₁.lift ψ (X.hom ≫ spMap (algebraMap K₁ Ω)) (by rw [hψ.w, c₁, Category.assoc])
  have π₁ : π ≫ ψ₁ = ψ := hψ₁.lift_fst _ _ _
  have π₂ : π ≫ X₁.hom = X.hom ≫ spMap (algebraMap K₁ Ω) := hψ₁.lift_snd _ _ _
  have hπ : IsPullback π X.hom X₁.hom (spMap (algebraMap K₁ Ω)) :=
    IsPullback.of_right (by rw [π₁, ← c₁]; exact hψ) π₂ hψ₁
  have πw : π ≫ w₁ = w := (hw₁.comp π).unique hw (by rw [← Category.assoc, π₂, Category.assoc, hp₁])
    (by rw [← Category.assoc, π₁])
  haveI : IsProper X₁.hom := MorphismProperty.of_isPullback (P := @IsProper) hψ₁ inferInstance
  obtain ⟨s', hs'⟩ := lbIso_descends_to_subfield_containing_finset K₁ Ω (algebraMap K₁ Ω) X₁ X π (P.L.pull ψ₁)
    (y.P.L.pull w₁) hπ inferInstance inferInstance (pull_isLB P.isLB _) (pull_isLB y.P.isLB _)
    ((lbIso_pull_both π P.isLB y.P.isLB).2 (by rw [π₁, πw]; exact hi))
  let K₂ := IntermediateField.adjoin K₁ (s' : Set Ω)
  haveI : FiniteDimensional K₁ K₂ :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsIntegral.isIntegral (R := K) x).tower_top
  haveI : NumberField K₁ := NumberField.of_module_finite K K₁
  haveI : NumberField K₂ := NumberField.of_module_finite K₁ K₂
  let X₂ : Over (Sp K₂) := Over.mk (pullback.snd X₁.hom (spMap (algebraMap K₁ K₂)))
  let χ : X₂.left ⟶ X₁.left := pullback.fst _ _
  have hχ : IsPullback χ X₂.hom X₁.hom (spMap (algebraMap K₁ K₂)) := IsPullback.of_hasPullback _ _
  have i₂ := (lbIso_pull_both χ P.isLB y.P.isLB).1 (hs' K₂ (algebraMap K₁ K₂) (algebraMap K₂ Ω) rfl
    (fun x hx => ⟨⟨x, IntermediateField.subset_adjoin _ _ hx⟩, rfl⟩) X₂ χ hχ)
  refine ⟨K₂, inferInstance, inferInstance, (algebraMap K₁ K₂).comp (algebraMap K K₁), fun F _ j y' φ hφ => ?_⟩
  have c₂ : spMap (j.comp ((algebraMap K₁ K₂).comp (algebraMap K K₁))) =
      (spMap j ≫ spMap (algebraMap K₁ K₂)) ≫ spMap (algebraMap K K₁) := by
    rw [spMap_comp, spMap_comp, Category.assoc]
  let a : y'.P.A.left ⟶ X₁.left := hψ₁.lift φ (y'.P.A.hom ≫ spMap j ≫ spMap (algebraMap K₁ K₂))
    (by rw [hφ.1.1.w, c₂]; simp only [Category.assoc])
  have a₁ : a ≫ ψ₁ = φ := hψ₁.lift_fst _ _ _
  have a₂ : a ≫ X₁.hom = y'.P.A.hom ≫ spMap j ≫ spMap (algebraMap K₁ K₂) := hψ₁.lift_snd _ _ _
  let b : y'.P.A.left ⟶ X₂.left := hχ.lift a (y'.P.A.hom ≫ spMap j) (by rw [a₂, Category.assoc])
  have b₁ : b ≫ χ = a := hχ.lift_fst _ _ _
  have i₃ := (lbIso_pull_both b P.isLB y.P.isLB).1
    (LBIso.chartPull (chartPullPull _ b b rfl) (chartPullPull _ b b rfl) i₂)
  rw [← Category.assoc, ← Category.assoc, b₁, a₁] at i₃
  refine known_of_point hL hT _ y y' (φ ≫ e.hom.left) (a ≫ w₁)
    ((hφ.1.comp (isGrpPullback_of_iso e)).congr (Category.comp_id _) rfl)
    ((spMap j ≫ spMap (algebraMap K₁ K₂)) ≫ p₁) (by rw [Category.assoc, q₁, c₂]) ?_ ?_
    (LBIso.trans y'.P.isLB (pull_isLB P.isLB _) (pull_isLB y.P.isLB _) hφ.2.2 i₃) hk
  · rw [c₂, Category.assoc _ (spMap (algebraMap K K₁))]
    exact r₁.comp _
  · rw [← Category.assoc, ← a₂, ← a₁, Category.assoc, Category.assoc]
    exact hw₁.comp a
end GlobalTheory.KeyFam.SameLam
