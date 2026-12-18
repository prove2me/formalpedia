-- Prove2me | solution 1 for GlobalTheory.Poinc.TestAtPt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:37:46.833203+00:00
-- url     : https://prove2.me/submissions/0b4e6e2f-d2fa-4b9d-b609-310db223066b

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
import Definitions.hex_c8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTestModelBaseChangeCompletedLocStatement
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsConstantCompletedLocalRingClosedPoiStatement
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalPointNormPsiCoordinateExpNegQuadraticStatement
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelTorsionLabelsExistStatement
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVectorStatement
import Definitions.hex_ff.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionStatement
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVecStatement
import Definitions.hex_67.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormTorsionSumShortestVectorEqStatement
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPointStatement
import Definitions.hex_3e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTestMatch
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroup
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b5.hex_5f.Thm_GlobalTheory_T_classicalPoint_norm_psi_coordinate_exp_neg_quadratic
import Theorems.hex_65.hex_66.Thm_GlobalTheory_T_exists_norm_torsionSum_shortestVector_eq
import Theorems.hex_d4.hex_7c.Thm_GlobalTheory_T_exists_uniformisedTestModel_baseChange_completedLocal
import Theorems.hex_22.hex_03.Thm_GlobalTheory_T_exists_weightZeroSection_unit_integralTorsionPoint
import Theorems.hex_81.hex_81.Thm_GlobalTheory_T_thetaConstant_bounded_by_shortestVector
import Theorems.hex_40.hex_be.Thm_GlobalTheory_T_torsionLabels_constant_completedLocalRing_closedPoint
import Theorems.hex_dc.hex_98.Thm_GlobalTheory_T_uniformisedModel_torsionLabels_exist
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_T_unitThetaConstants_generate_integralTorsion
import Theorems.hex_31.hex_47.Thm_GlobalTheory_T_weightSpace_values_integralTorsion_bound_shortestVector
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_e0.hex_ad.Thm_GlobalTheory_UnramSub_range
import Theorems.hex_60.hex_1c.Thm_GlobalTheory_UnramSub_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_ZH_RatModel_Cen_norm_val_le_one
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ZH_RatModel_norm_val_le_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_ZH_exists_test_match
import Theorems.hex_44.hex_4e.Thm_GlobalTheory_ZH_uTors_closed
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TestAtPt
namespace GlobalTheory.Poinc.TestAtPt
theorem _root_.solution : ∀ (o' Ω : Type) [CommRing o'] [Field Ω] [Algebra o' Ω] [ArithBase o' Ω] (S : ThetaSys o' Ω) (ρ : S.Real), S.Big → ∀ (M : RatModel o' Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (FinalForm : ZHOut ρ M U₀ EE), S.admitted M U₀ → S.IsEE M U₀ EE → ∀ x : M.Z, IsClosed ({x} : Set M.Z) → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (j : M.Z.presheaf.stalk x →+* R), GlobalTheory.Mum.Base R → IsCpl j → ∀ (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (gm : G.left ⟶ FinalForm.G.left), IsGrpPullback G FinalForm.G (spMap j ≫ M.Z.fromSpecStalk x) gm → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (U : Unif (maximalIdeal R) D A G), LBIso U.LG.L (FinalForm.L.L.pull gm) → (∀ y, PsiUnitOn D.toPre y ((spMap j ≫ M.Z.fromSpecStalk x) ⁻¹' abLocus FinalForm.G)) → ∃ yy : S.Gam →+ D.toPre.X ⧸ (nsmulAddMonoidHom (S.r * S.N) : D.toPre.X →+ D.toPre.X).range, ∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) (ev : R →+* OO p), M.Cen U₀ x y → spMap ev ≫ (spMap j ≫ M.Z.fromSpecStalk x) = y → ∀ y₀ : S.R →+* PadicAlgCl p, S.At M y y₀ → ∃ (τ : S.Test p y₀) (ε : D.toPre.X ≃+ τ.X), (∀ α s, PsiCoord D.toPre α s → ‖(ev s : PadicAlgCl p)‖ = Real.exp (-τ.q (ε α))) ∧ ∀ a α, yy a = QuotientAddGroup.mk α ↔ τ.yy a = QuotientAddGroup.mk (ε α) := by
  intro o' Ω _ _ _ _ S ρ hBig M U₀ EE FinalForm hAdm hEE x hx R _ _ _ j hBase hCpl G _ _ gm hpb D A U hLB hPsi
  obtain ⟨yy, hyy⟩ := GlobalTheory.T.torsionLabels_constant_completedLocalRing_closedPoint o' Ω S ρ hBig M U₀ EE FinalForm hAdm hEE x hx R j hBase hCpl G gm hpb D A U hLB hPsi
  refine ⟨yy, ?_⟩
  intro p _ y ev hCen hev y₀ hAt
  obtain ⟨u, ε₀, hbc⟩ := GlobalTheory.T.exists_uniformisedTestModel_baseChange_completedLocal o' Ω S ρ hBig M U₀ EE FinalForm hAdm hEE x hx R j hBase hCpl G gm hpb D A U hLB hPsi
    p y ev hCen hev y₀ hAt
  have hint : ∀ a : o', ‖y₀ (algebraMap o' S.R a)‖ ≤ 1 := by
    intro a
    rw [hAt]
    exact hCen.norm_val_le_one ((M.O x).algebraMap_mem a)
  have hL := GlobalTheory.firstFiveLaws.1
  have hL2 := GlobalTheory.firstFiveLaws.2.1
  have hT := GlobalTheory.ZH.uTors_closed
  obtain ⟨l⟩ := GlobalTheory.T.uniformisedModel_torsionLabels_exist hL hL2 hT o' Ω S ρ p y₀ u hint
  obtain ⟨τ, e, hq, hy⟩ := exists_test_match o' Ω S ρ p y₀ u l
    (GlobalTheory.T.thetaConstant_bounded_by_shortestVector hL hL2 hT o' Ω S ρ p y₀ u l hint) (GlobalTheory.T.unitThetaConstants_generate_integralTorsion hL hL2 hT o' Ω S ρ p y₀ u l hint)
    (GlobalTheory.T.weightSpace_values_integralTorsion_bound_shortestVector hL hL2 hT o' Ω S ρ p y₀ u l hint) (GlobalTheory.T.exists_norm_torsionSum_shortestVector_eq hL hL2 hT o' Ω S ρ p y₀ u l hint)
    (GlobalTheory.T.exists_weightZeroSection_unit_integralTorsionPoint hL hL2 hT o' Ω S ρ p y₀ u l hint)
  refine ⟨τ, ε₀.trans e.symm, ?_, ?_⟩
  · intro α s hs
    rw [GlobalTheory.T.classicalPoint_norm_psi_coordinate_exp_neg_quadratic o' Ω S ρ M U₀ EE FinalForm R G gm D A U p y₀ ev u ε₀ hbc l α s hs, AddEquiv.trans_apply, hq,
      AddEquiv.apply_symm_apply]
  · intro a α
    rw [hyy p y ev hCen hev y₀ hAt u ε₀ hbc l a α, AddEquiv.trans_apply, hy, AddEquiv.apply_symm_apply]
end GlobalTheory.Poinc.TestAtPt
