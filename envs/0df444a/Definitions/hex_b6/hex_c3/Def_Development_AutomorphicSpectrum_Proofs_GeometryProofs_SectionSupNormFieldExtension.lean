-- Prove2me | Definitions.hex_b6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtension
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:39.17028+00:00
-- url     : https://prove2.me/theorems/b6c373d7-7ab0-5e9a-8578-febfb014e8f8
-- title:
--   Section Sup Norm Field Extension
-- statement:
--   Definitions and structural lemmas for Section Sup Norm Field Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionSupNormFieldExtension.lean

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_49.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameB
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Theorems.hex_53.hex_4f.Thm_CoverDenseAlt_one_left
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_7a.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_ChartDer_one_left
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_9f.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_one_left
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_zero
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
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
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_7c.hex_a5.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_valAt__comp_88757af08841
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_5e.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_IsGrpPullback_one_left
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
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
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.ExtTrans
open ReciprocityTheory.ChartRestriction.G.DVR
section Value
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
abbrev PowB {Y : Scheme.{0}} (M : LB Y) (n : ℕ) : LB Y := LB.LinComb M (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (n : ℤ))
theorem mem_powB {Y : Scheme.{0}} {M : LB Y} {n : ℕ} {y : Y} {j : Fin 1 → M.ι} : y ∈ (PowB M n).U j ↔ y ∈ M.U (j 0) :=
  ⟨fun h => Set.mem_iInter.1 h 0, fun h => Set.mem_iInter.2 fun k => by rw [Subsingleton.elim k 0]; exact h⟩
theorem powIso_le (n : ℕ) (p : (PUnit → Fin 1 → L.ι) × (Fin 1 → L'.ι)) :
    ((PowB L n).pull F).U p.1 ⊓ (PowB L' n).U p.2 ≤ (L.pull F).U (fun _ => p.1 PUnit.unit 0) ⊓ L'.U (p.2 0) :=
  fun _ hy => ⟨mem_pull.2 (mem_powB.1 (mem_pull.1 hy.1)), mem_powB.1 hy.2⟩
def powIso (w : LB.Iso L' (L.pull F)) (n : ℕ) : LB.Iso (PowB L' n) ((PowB L n).pull F) where
  s := fun p => res (powIso_le n p) (w.s (fun _ => p.1 PUnit.unit 0, p.2 0)) ^ n
def wv {Ω : Type} [Field Ω] (w : LB.Iso L' (L.pull F)) (x : Sp Ω ⟶ X') (j : L.ι) (k : L'.ι) : Ω :=
  valF x ((L.pull F).U (fun _ => j) ⊓ L'.U k) (w.s (fun _ => j, k)).val
theorem toStk_wv {Ω : Type} [Field Ω] (w : LB.Iso L' (L.pull F)) (x : Sp Ω ⟶ X') (z : Sp Ω) {j : L.ι} {k : L'.ι}
    (hj : (x ≫ F) z ∈ L.U j) (hk : x z ∈ L'.U k) : toStk z (wv w x j k) = (gw w x z j k).val :=
  toStk_valF x ((L.pull F).U (fun _ => j) ⊓ L'.U k) z ⟨mem_pull.2 hj, hk⟩ _
theorem wv_ne {Ω : Type} [Field Ω] (w : LB.Iso L' (L.pull F)) (x : Sp Ω ⟶ X') (z : Sp Ω) {j : L.ι} {k : L'.ι}
    (hj : (x ≫ F) z ∈ L.U j) (hk : x z ∈ L'.U k) : wv w x j k ≠ 0 := fun h => by
  have := toStk_wv w x z hj hk
  rw [h, map_zero] at this
  exact (gw w x z j k).ne_zero this.symm
theorem wv_trans {w : LB.Iso L' (L.pull F)} (hw : PGen w) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X') (z : Sp Ω) {j j' : L.ι}
    {k k' : L'.ι} (hj : (x ≫ F) z ∈ L.U j) (hj' : (x ≫ F) z ∈ L.U j') (hk : x z ∈ L'.U k) (hk' : x z ∈ L'.U k') :
    wv w x j k * valF x _ (L'.g k k').val = valF (x ≫ F) _ (L.g j j').val * wv w x j' k' := by
  apply (toStk z).injective
  rw [map_mul, map_mul, toStk_wv w x z hj hk, toStk_wv w x z hj' hk', toStk_valF x (L'.U k ⊓ L'.U k') z ⟨hk, hk'⟩,
    toStk_valF (x ≫ F) (L.U j ⊓ L.U j') z ⟨hj, hj'⟩, hw _ x z j j' k k' hj hj' hk hk']
  simp only [← Units.val_mul]
  congr 1
  rw [mul_right_comm, _root_.mul_assoc, _root_.mul_assoc, inv_mul_cancel_left]
end Value
section Frame
open ReciprocityTheory.ChartRestriction.G.TB.ValAt ReciprocityTheory.ChartRestriction.G.PullbackSections
abbrev pt₀ : Sp ℂ := (default : PrimeSpectrum ℂ)
theorem valF_pull_g {Y X₀ : Scheme.{0}} (M : LB X₀) (Φ : Y ⟶ X₀) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ Y) (z : Sp Ω)
    (J J' : PUnit → M.ι) (h : (x ≫ Φ) z ∈ M.U (J PUnit.unit)) (h' : (x ≫ Φ) z ∈ M.U (J' PUnit.unit)) :
    valF x ((M.pull Φ).U J ⊓ (M.pull Φ).U J') ((M.pull Φ).g J J').val =
      valF (x ≫ Φ) (M.U (J PUnit.unit) ⊓ M.U (J' PUnit.unit)) (M.g (J PUnit.unit) (J' PUnit.unit)).val := by
  have a : x z ∈ (M.pull Φ).U J := mem_pull.2 h
  have b : x z ∈ (M.pull Φ).U J' := mem_pull.2 h'
  apply (toStk z).injective
  rw [toStk_valF x ((M.pull Φ).U J ⊓ (M.pull Φ).U J') z ⟨a, b⟩,
    toStk_valF (x ≫ Φ) (M.U (J PUnit.unit) ⊓ M.U (J' PUnit.unit)) z ⟨h, h'⟩, gm_pull_g M Φ x z J J' a b]
theorem valF_g_self {X₀ : Scheme.{0}} {M : LB X₀} (hM : M.IsLB) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X₀) (z : Sp Ω) {i : M.ι}
    (h : x z ∈ M.U i) : valF x (M.U i ⊓ M.U i) (M.g i i).val = 1 := by
  apply (toStk z).injective
  rw [toStk_valF x (M.U i ⊓ M.U i) z ⟨h, h⟩, gm_self hM x z h, map_one]
  rfl
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ X'} {g : ℕ}
def chartOf (hL' : L'.IsLB) (x : Sp ℂ ⟶ X') : L'.ι := (exists_chart hL' (x pt₀)).choose
theorem chartOf_mem (hL' : L'.IsLB) (x : Sp ℂ ⟶ X') : x pt₀ ∈ L'.U (chartOf hL' x) :=
  (exists_chart hL' (x pt₀)).choose_spec
def pz (u : HolUnif A (L'.pull φ) g) (z : Fin g → ℂ) : Sp ℂ ⟶ X' := (u.ex z).left ≫ φ
def moveFr (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F)) (u : HolUnif A (L'.pull φ) g) (j : L.ι) (z : Fin g → ℂ) : ℂ :=
  wv w (pz u z) j (chartOf hL' (pz u z)) * u.fr (fun _ => chartOf hL' (pz u z)) z
theorem top_pull (u : HolUnif A (L'.pull φ) g) (z : Fin g → ℂ) (k : L'.ι) :
    ⊤ ≤ (u.ex z).left ⁻¹ᵁ (L'.pull φ).U (fun _ => k) ↔ pz u z pt₀ ∈ L'.U k :=
  (top_le_iff_mem (u.ex z).left _ pt₀).trans mem_pull
theorem top_pull₂ (u : HolUnif A (L'.pull φ) g) (z : Fin g → ℂ) (J : PUnit → L.ι) :
    ⊤ ≤ (u.ex z).left ⁻¹ᵁ (L.pull (φ ≫ F)).U J ↔ (pz u z ≫ F) pt₀ ∈ L.U (J PUnit.unit) :=
  (top_le_iff_mem (u.ex z).left _ pt₀).trans mem_pull
theorem moveFr_eq {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (u : HolUnif A (L'.pull φ) g)
    {j : L.ι} {k : L'.ι} {z : Fin g → ℂ} (hj : (pz u z ≫ F) pt₀ ∈ L.U j) (hk : pz u z pt₀ ∈ L'.U k) :
    moveFr hL' w u j z = wv w (pz u z) j k * u.fr (fun _ => k) z := by
  have h₀ := chartOf_mem hL' (pz u z)
  have e := wv_trans hw (pz u z) pt₀ hj hj h₀ hk
  rw [valF_g_self hL _ pt₀ hj, _root_.one_mul] at e
  have c := u.fr_compat (fun _ => chartOf hL' (pz u z)) (fun _ => k) z
    ((top_le_iff_mem _ _ pt₀).2 ⟨mem_pull.2 h₀, mem_pull.2 hk⟩)
  have v : valAt' (u.ex z).left _ ((L'.pull φ).g (fun _ => chartOf hL' (pz u z)) (fun _ => k)).val =
      valF (pz u z) _ (L'.g (chartOf hL' (pz u z)) k).val := valF_pull_g L' φ (u.ex z).left pt₀ _ _ h₀ hk
  rw [moveFr, c, v, ← _root_.mul_assoc, e]
end Frame
section Move
open ReciprocityTheory.ChartRestriction.G.TB.ValAt ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ X'} {g : ℕ}
theorem moveFr_hol {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (u : HolUnif A (L'.pull φ) g)
    (J : PUnit → L.ι) :
    DifferentiableOn ℂ (moveFr hL' w u (J PUnit.unit)) {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (L.pull (φ ≫ F)).U J} := by
  intro z₀ hz₀
  set j := J PUnit.unit with hjdef
  have hj₀ : (pz u z₀ ≫ F) pt₀ ∈ L.U j := (top_pull₂ u z₀ J).1 hz₀
  set k := chartOf hL' (pz u z₀) with hkdef
  have hk₀ : pz u z₀ pt₀ ∈ L'.U k := chartOf_mem hL' _
  let V : X'.Opens := (L.pull F).U (fun _ => j) ⊓ L'.U k
  have hol := u.hol (φ ⁻¹ᵁ V) ((φ.app V).hom (w.s (fun _ => j, k)).val)
  have mem₀ : z₀ ∈ {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (φ ⁻¹ᵁ V)} :=
    (top_le_iff_mem (u.ex z₀).left _ pt₀).2 (show pz u z₀ pt₀ ∈ V from ⟨mem_pull.2 hj₀, hk₀⟩)
  have inV : ∀ z, z ∈ {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (φ ⁻¹ᵁ V)} → pz u z pt₀ ∈ V := fun z hz =>
    (top_le_iff_mem (u.ex z).left _ pt₀).1 hz
  have nhd := hol.1.mem_nhds mem₀
  have d₁ : DifferentiableAt ℂ (fun z => valAt' (u.ex z).left (φ ⁻¹ᵁ V) ((φ.app V).hom (w.s (fun _ => j, k)).val)) z₀ :=
    (hol.2 z₀ mem₀).differentiableAt nhd
  have d₂ : DifferentiableAt ℂ (u.fr (fun _ => k)) z₀ := by
    have open₂ : {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (L'.pull φ).U (fun _ => k)} ∈ nhds z₀ :=
      Filter.mem_of_superset nhd fun z hz => (top_pull u z k).2 (inV z hz).2
    exact (u.fr_hol (fun _ => k) z₀ (mem_of_mem_nhds open₂)).differentiableAt open₂
  refine ((d₁.mul d₂).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [nhd] with z hz
  have h := inV z hz
  have hjz : (pz u z ≫ F) pt₀ ∈ L.U j := (mem_pull (L := L) (F := F) (J := fun _ => j)).1 h.1
  exact (moveFr_eq hw hL hL' u hjz h.2).trans (congrArg (· * _) (valAt'_comp _ φ V _).symm)
def moveUnif {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (u : HolUnif A (L'.pull φ) g) :
    HolUnif A (L.pull (φ ≫ F)) g where
  ex := u.ex
  ex_add := u.ex_add
  ex_onto := u.ex_onto
  Λ := u.Λ
  ker := u.ker
  discrete := u.discrete
  full := u.full
  hol := u.hol
  fr J z := moveFr hL' w u (J PUnit.unit) z
  fr_hol J := moveFr_hol hw hL hL' u J
  fr_ne J z hz := by
    have hj := (top_pull₂ u z J).1 hz
    have h₀ := chartOf_mem hL' (pz u z)
    exact mul_ne_zero (wv_ne w _ pt₀ hj h₀) (u.fr_ne _ z ((top_pull u z _).2 h₀))
  fr_compat J J' z hz := by
    have hm := (top_le_iff_mem _ _ pt₀).1 hz
    have hj := (top_pull₂ u z J).1 ((top_le_iff_mem _ _ pt₀).2 hm.1)
    have hj' := (top_pull₂ u z J').1 ((top_le_iff_mem _ _ pt₀).2 hm.2)
    have h₀ := chartOf_mem hL' (pz u z)
    have e := wv_trans hw (pz u z) pt₀ hj hj' h₀ h₀
    rw [valF_g_self hL' _ pt₀ h₀, _root_.mul_one] at e
    have v : valAt' (u.ex z).left _ ((L.pull (φ ≫ F)).g J J').val =
        valF (pz u z ≫ F) _ (L.g (J PUnit.unit) (J' PUnit.unit)).val :=
      (valF_pull_g L (φ ≫ F) (u.ex z).left pt₀ J J' hj hj').trans (by
        rw [show (u.ex z).left ≫ φ ≫ F = pz u z ≫ F from (Category.assoc _ _ _).symm])
    rw [v, moveFr, moveFr, ← _root_.mul_assoc, e]
theorem moveUnif_fr {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (u : HolUnif A (L'.pull φ) g)
    {j : L.ι} {k : L'.ι} {z : Fin g → ℂ} (hj : (pz u z ≫ F) pt₀ ∈ L.U j) (hk : pz u z pt₀ ∈ L'.U k) :
    (moveUnif hw hL hL' u).fr (fun _ => j) z = wv w (pz u z) j k * u.fr (fun _ => k) z :=
  moveFr_eq hw hL hL' u hj hk
theorem moveUnif_isAH {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB)
    {u : HolUnif A (L'.pull φ) g} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (h : u.IsAH Hm χ) :
    (moveUnif hw hL hL' u).IsAH Hm χ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, h₂, h₃, fun l J z hz => ?_⟩
  have hj := (top_pull₂ u z J).1 hz
  have ex : u.ex (z + (l : Fin g → ℂ)) = u.ex z := by
    rw [u.ex_add, (u.ker _).2 l.2, _root_.mul_one]
  have ep : pz u (z + (l : Fin g → ℂ)) = pz u z := by rw [pz, pz, ex]
  have h₀ := chartOf_mem hL' (pz u z)
  have e₁ := moveFr_eq hw hL hL' u hj h₀
  have e₂ := moveFr_eq (z := z + (l : Fin g → ℂ)) hw hL hL' u (by rw [ep]; exact hj) (by rw [ep]; exact h₀)
  rw [ep] at e₂
  have e₃ := h₄ l (fun _ => chartOf hL' (pz u z)) z ((top_pull u z _).2 h₀)
  show moveFr hL' w u (J PUnit.unit) z = _ * moveFr hL' w u (J PUnit.unit) (z + (l : Fin g → ℂ))
  rw [e₁, e₂, e₃]
  ring
end Move
section Arch
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {f : S' ⟶ S} {F : G'.left ⟶ G.left} {P : RigLB G} {P' : RigLB G'} {w : LB.Iso P'.L (P.L.pull F)} {g : ℕ}
theorem pt_zero {z' : Sp ℂ ⟶ S'} (a' : ArchFrame P' z' g) : pz a'.u 0 = z' ≫ eSec G' := by
  have e : a'.u.ex 0 = 1 := (a'.u.ker 0).2 a'.u.Λ.zero_mem
  have o := Out.PullGtPf.IsGrpPullback.one_left a'.cart
  have e₁ : (1 : 𝟙_ (Over (Sp ℂ)) ⟶ a'.A) = η[a'.A] := by rw [Hom.one_def]; simp
  rw [pz, e, e₁]
  exact o
def moveFrame (gp : IsGrpPullback G' G f F) (hw : PGen w)
    (hr : PMaps w (K := PUnit) (fun _ => eSec G') (fun _ => eSec G) (fun _ => 1) P'.rig P.rig f)
    {z' : Sp ℂ ⟶ S'} {z : Sp ℂ ⟶ S} (hz : z = z' ≫ f) (a' : ArchFrame P' z' g) : ArchFrame P z g where
  A := a'.A
  grp := a'.grp
  φ := a'.φ ≫ F
  cart := (a'.cart.comp gp).congr hz.symm rfl
  u := moveUnif hw P.isLB P'.isLB a'.u
  Hm := a'.Hm
  χ := a'.χ
  ah := moveUnif_isAH hw P.isLB P'.isLB a'.ah
  rig i hi := by
    subst hz
    have hb := pt_zero a'
    have hj : (pz a'.u 0 ≫ F) pt₀ ∈ P.L.U i := (top_le_iff_mem _ _ pt₀).1 hi
    have h₀ := chartOf_mem P'.isLB (pz a'.u 0)
    generalize chartOf P'.isLB (pz a'.u 0) = k at h₀
    have e₀ := moveUnif_fr hw P.isLB P'.isLB a'.u hj h₀
    have e₁ := a'.rig k ((top_le_iff_mem _ _ pt₀).2 h₀)
    rw [hb] at hj h₀ e₀
    have hm' : z' pt₀ ∈ LB.wchart P'.L (fun _ : PUnit => eSec G') (fun _ => k) := Set.mem_iInter.2 fun _ => h₀
    have ec : (z' ≫ eSec G') ≫ F = (z' ≫ f) ≫ eSec G := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (z' ≫ ·) (Out.PullGtPf.IsGrpPullback.one_left gp)
    have hm : (z' ≫ f) pt₀ ∈ LB.wchart P.L (fun _ : PUnit => eSec G) (fun _ => i) := Set.mem_iInter.2 fun _ => by
      have := hj
      rw [ec] at this
      exact this
    have e := hr (Sp ℂ) z' pt₀ (fun _ => i) (fun _ => k) (fun _ => hj) (fun _ => h₀)
    simp only [Finset.univ_unique, Finset.prod_singleton, zpow_one] at e
    refine e₀.trans ?_
    rw [e₁]
    apply (toStk pt₀).injective
    rw [map_mul, toStk_wv w _ pt₀ hj h₀, toStk_valF (z' ≫ f) ((P.L.pull (eSec G)).U fun _ => i) pt₀ hm,
      toStk_valF z' ((P'.L.pull (eSec G')).U fun _ => k) pt₀ hm']
    exact (congrArg Units.val e).symm
end Arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.Ar.Sl.ExtTrans
end


