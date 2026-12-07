-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.ArchEq.PieceAt.mem_pieceSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:50.147504+00:00
-- url     : https://prove2.me/submissions/74558712-f274-45ac-9096-9ba615fd50bc

import Mathlib
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_10.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticoneStatement
import Definitions.hex_25.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointsEqIffSameTorusOrbitStatement
import Definitions.hex_4a.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnderOfSameOrbitStatement
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_77.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetOnlyNull
import Definitions.hex_1a.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartZeroSet
import Definitions.hex_af.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionRegularOnNonvanishingChart
import Theorems.hex_29.hex_ff.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_PieceAt_exists_localInverse
import Theorems.hex_b5.hex_e8.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_PieceAt_eq_scale_vecAt
import Theorems.hex_95.hex_14.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_PieceAt_over_scale_vecAt
import Theorems.hex_bf.hex_da.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_PieceAt_over_liftOf
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_PieceAt_differentiableOn_vecAt
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_49.hex_c5.Thm_GlobalTheory_CompanionTheory_MPDict_isMultiProjPrime_ptIdeal
import Theorems.hex_76.hex_63.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_ratios_eq_of_sameOrbit
import Theorems.hex_13.hex_59.Thm_GlobalTheory_CompanionTheory_MixZ_Orbit_exists_ne_zero_of_isUnder
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_99.hex_61.Thm_GlobalTheory_T_isUnder_of_same_orbit
import Theorems.hex_b8.hex_a6.Thm_GlobalTheory_T_points_eq_iff_same_torus_orbit
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_01.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IsDegZeroSmooth_mul_ac2f2d59f4e1
import Theorems.hex_e3.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_differentiableAt_proj_segre_36c3e8284232
import Theorems.hex_bb.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_differentiableAt_ratio_f91644499ea4
import Theorems.hex_9a.hex_74.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_inv_smul_eq_cons_954153cdf7f0
import Theorems.hex_48.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_segre_scaleBlock_71f3a993f711
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_74.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_scaleBlock
import Theorems.hex_e3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_scaleBlock_mem_zeroLocus
import Theorems.hex_49.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segre_differentiableAt
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ArchEq GlobalTheory.CompanionTheory.MixZ.ArchEq.PieceAt
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (scaleBlock scaleBlock_mem_zeroLocus eval_scaleBlock segre_differentiableAt)
open GroundTheory.Heights₂.Heights.PtsSheetOnlyNull (ratio inv_smul_eq_cons segre_scaleBlock differentiableAt_ratio)
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {D : ℕ}
namespace GlobalTheory.CompanionTheory.MixZ.ArchEq.PieceAt
theorem _root_.solution : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (D : ℕ)
    (Ψ : GlobalTheory.CompanionTheory.MixZ.ArchEq.LinProj n D) (N : Pol n) (a : Fin (m + 1) → ℕ), IsMultiHomog N a →
    ∀ (c : GlobalTheory.AlgChart (i ≫ mpStr ℤ m n) σ₀ D) (y : GlobalTheory.CxPts (i ≫ mpStr ℤ m n) σ₀) (z : (Σ k, Bk n k) → ℂ),
      y ∈ c.e.source → GlobalTheory.CompanionTheory.MixZ.ArchEq.Over i y z → eval z (map (Int.castRingHom ℂ) N) ≠ 0 → Ψ (segre z) 0 ≠ 0 →
      GlobalTheory.CompanionTheory.MixZ.ArchEq.IsRegAt i Ψ c y → y ∈ GlobalTheory.CompanionTheory.MixZ.ArchEq.pieceSet i Ψ N := by
  intro m n X _ i _ D Ψ N a hN c y z hyc hz hNz h0 hreg
  choose p hp using fun k => GlobalTheory.CompanionTheory.MixZ.Orbit.exists_ne_zero_of_isUnder hz k
  have hyk : ∀ k, PtsOver.map i rfl _ y ∈ ptsIn (mpStr ℤ m n) σ₀ (blockChart n k (p k)) :=
    fun k => (hz k (p k)).1.2 (hp k)

  have hy0 : y ∈ ptsIn (i ≫ mpStr ℤ m n) σ₀ (i ⁻¹ᵁ mchart p) := by
    refine GlobalTheory.CxPts.mem_ptsIn.2 (Set.mem_iInter.2 fun k => ?_)
    exact GlobalTheory.CxPts.mem_ptsIn.1 (hyk k)
  set v₀ := c.finChart y with hv₀
  have hsymm0 : c.finChart.symm v₀ = y := c.finChart.left_inv hyc
  let lam : (Fin D → ℂ) → (Σ k, Bk n k) → ℂ :=
    fun v q => z ⟨q.1, p q.1⟩ * vecAt i p (c.finChart.symm v) q
  let S : Set (Fin D → ℂ) :=
    c.finChart.target ∩ c.finChart.symm ⁻¹' ptsIn (i ≫ mpStr ℤ m n) σ₀ (i ⁻¹ᵁ mchart p)
  have hSo : IsOpen S := c.finChart.isOpen_inter_preimage_symm (isOpen_ptsIn _)
  have hv₀S : v₀ ∈ S := ⟨c.finChart.map_source hyc, by
    change c.finChart.symm v₀ ∈ ptsIn (i ≫ mpStr ℤ m n) σ₀ (i ⁻¹ᵁ mchart p)
    rw [hsymm0]; exact hy0⟩
  have hlamd : ∀ v ∈ S, DifferentiableAt ℂ lam v := by
    intro v hv
    have h1 := (differentiableOn_vecAt i p c).differentiableAt (hSo.mem_nhds hv)
    refine differentiableAt_pi.2 fun q => ?_
    exact (differentiableAt_const _).fun_mul (differentiableAt_pi.1 h1 q)
  have hlam0 : lam v₀ = z := by
    have := eq_scale_vecAt (p := p) hz hp
    funext q
    have h2 := congrFun this q
    show z ⟨q.1, p q.1⟩ * vecAt i p (c.finChart.symm v₀) q = z q
    rw [hsymm0]; exact h2
  let F : (Fin D → ℂ) → ℂ := fun v => Ψ (segre (lam v)) 0 * eval (lam v) (map (Int.castRingHom ℂ) N)
  have hFc : ContinuousOn F S := by
    intro v hv
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : DifferentiableAt ℂ (fun v => Ψ (segre (lam v))) v :=
      GroundTheory.Heights₂.Heights.PtsSheetOnlyNull.differentiableAt_proj_segre Ψ (hlamd v hv)
    have h2 : ContinuousAt (fun v => Ψ (segre (lam v)) 0) v := (differentiableAt_pi.1 h1 0).continuousAt
    have h3 : ContinuousAt (fun v => eval (lam v) (map (Int.castRingHom ℂ) N)) v :=
      (MvPolynomial.continuous_eval _).continuousAt.comp (hlamd v hv).continuousAt
    exact h2.mul h3
  let O : Set (Fin D → ℂ) := S ∩ F ⁻¹' {0}ᶜ
  have hOo : IsOpen O := hFc.isOpen_inter_preimage hSo isOpen_compl_singleton
  have hv₀O : v₀ ∈ O := ⟨hv₀S, by
    show F v₀ ≠ 0
    simp only [F, hlam0]
    exact mul_ne_zero h0 hNz⟩
  have hΨ0 : ∀ v ∈ O, Ψ (segre (lam v)) 0 ≠ 0 := fun v hv => left_ne_zero_of_mul hv.2
  have hNv : ∀ v ∈ O, eval (lam v) (map (Int.castRingHom ℂ) N) ≠ 0 :=
    fun v hv => right_ne_zero_of_mul hv.2
  have hchart : ∀ v ∈ S, ∀ k, PtsOver.map i rfl _ (c.finChart.symm v) ∈
      ptsIn (mpStr ℤ m n) σ₀ (blockChart n k (p k)) := fun v hv k =>
    GlobalTheory.CxPts.ptsIn_mono (mchart_le p k) hv.2
  have hlamU : ∀ v ∈ S, Over i (c.finChart.symm v) (lam v) ∧
      lam v ∈ mcPts (ptIdeal (i (genericPoint X))) := fun v hv =>
    over_scale_vecAt i p (hchart v hv) (fun k => z ⟨k, p k⟩) hp
  have hτ : ∀ v ∈ O, projCoord i Ψ (c.finChart.symm v) = ratios Ψ (lam v) := by
    intro v hv
    have h1 := (hlamU v hv.1).1
    have h2 := over_liftOf h1
    exact ratios_eq_of_sameOrbit Ψ
      ((GlobalTheory.T.points_eq_iff_same_torus_orbit m n X i _ _ _ _ h2 h1).1 rfl) (hΨ0 v hv)
  have hτd : DifferentiableOn ℂ (projCoord i Ψ ∘ c.finChart.symm) O := by
    intro v hv
    have h1 : DifferentiableAt ℂ (fun v' => ratio (Ψ (segre (lam v')))) v :=
      differentiableAt_ratio Ψ (hlamd v hv.1) (hΨ0 v hv)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hOo.mem_nhds hv] with v' hv'
    exact hτ v' hv'
  obtain ⟨φ, hφ0, hφO, hφτ, hφd⟩ := exists_localInverse hOo hτd hv₀O hreg
  have hφt : ∀ t ∈ φ.target, φ.symm t ∈ O := fun t ht => hφO (φ.map_target ht)
  have hφr : ∀ t ∈ φ.target, ratios Ψ (lam (φ.symm t)) = t := by
    intro t ht
    have h1 := hτ _ (hφt t ht)
    have h2 := hφτ (φ.symm t)
    rw [φ.right_inv ht] at h2
    exact (h2.trans h1).symm
  refine ⟨c.finChart.trans φ, fun t => scaleBlock 0 (Ψ (segre (lam (φ.symm t))) 0)⁻¹ (lam (φ.symm t)),
    ⟨⟨c, fun w hw => ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at hw
    exact hw.1
  · intro t ht
    rw [OpenPartialHomeomorph.trans_target] at ht
    have htt := ht.1
    have hO' := hφt t htt
    have hd1 : DifferentiableAt ℂ φ.symm t := (hφd t htt).differentiableAt (φ.open_target.mem_nhds htt)
    have hg : DifferentiableAt ℂ (fun t => lam (φ.symm t)) t := (hlamd _ hO'.1).comp t hd1
    have hp1 : DifferentiableAt ℂ (fun v => Ψ (segre (lam v))) (φ.symm t) :=
      GroundTheory.Heights₂.Heights.PtsSheetOnlyNull.differentiableAt_proj_segre Ψ (hlamd _ hO'.1)
    have hc : DifferentiableAt ℂ (fun t => (Ψ (segre (lam (φ.symm t))) 0)⁻¹) t :=
      ((differentiableAt_pi.1 hp1 0).fun_inv (hΨ0 _ hO')).comp t hd1
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun q => ?_)
    simp only [scaleBlock]
    split_ifs
    · exact hc.fun_mul (differentiableAt_pi.1 hg q)
    · exact (differentiableAt_const _).fun_mul (differentiableAt_pi.1 hg q)
  · intro t ht
    rw [OpenPartialHomeomorph.trans_target] at ht
    have htt := ht.1
    have hO' := hφt t htt
    have hsy : (c.finChart.trans φ).symm t = c.finChart.symm (φ.symm t) := rfl
    have hcne := inv_ne_zero (hΨ0 _ hO')
    obtain ⟨hU, hM⟩ := hlamU _ hO'.1
    have hG : scaleBlock (0 : Fin (m + 1)) (Ψ (segre (lam (φ.symm t))) 0)⁻¹ (lam (φ.symm t)) =
        fun q => (fun k : Fin (m + 1) => if k = 0 then (Ψ (segre (lam (φ.symm t))) 0)⁻¹ else 1) q.1 *
          lam (φ.symm t) q := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsy]
      refine GlobalTheory.T.isUnder_of_same_orbit m n _ _ _ hU ⟨fun k : Fin (m + 1) => if k = 0 then (Ψ (segre (lam (φ.symm t))) 0)⁻¹ else 1, fun k => ?_, hG⟩
      dsimp only
      split_ifs
      · exact hcne
      · exact one_ne_zero
    · exact scaleBlock_mem_zeroLocus _ (isMultiProjPrime_ptIdeal m n _).2.1 0 hcne hM
    · simp only [segre_scaleBlock, map_smul]
      rw [inv_smul_eq_cons _ (hΨ0 _ hO')]
      exact congrArg _ (hφr t htt)
    · rw [eval_scaleBlock 0 _ _ N a hN]
      exact mul_ne_zero (pow_ne_zero _ hcne) (hNv _ hO')
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hyc, hφ0⟩
end GlobalTheory.CompanionTheory.MixZ.ArchEq.PieceAt
