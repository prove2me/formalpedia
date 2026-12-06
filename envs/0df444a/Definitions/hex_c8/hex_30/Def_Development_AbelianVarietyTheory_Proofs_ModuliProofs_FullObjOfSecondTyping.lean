-- Prove2me | Definitions.hex_c8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfSecondTyping
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfSecondTyping
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:18.64143+00:00
-- url     : https://prove2.me/theorems/c8300679-359b-5d7f-ac78-48e2d04ce25a
-- title:
--   Full Obj Of Second Typing
-- statement:
--   Definitions and structural lemmas for Full Obj Of Second Typing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FullObjOfSecondTyping.lean

import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FullLevelModel
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOnTorsion
import Definitions.hex_53.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullLevelChangeActsOnUnitaryFamily
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullLevelObjectPullbackExistsAndFull
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelDataPullbackOfLevelMap
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_68.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleSurjectiveLevelMap
import Definitions.hex_c3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelChangeExtendsBaseModel
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapsClosed
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_10.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaOfPushInvertible
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_f4.hex_79.Thm_GlobalTheory_AmpleLocal_relAmple_of_locally
import Theorems.hex_01.hex_ee.Thm_GlobalTheory_BaseRing_finiteType_RZ
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6a.hex_96.Thm_GlobalTheory_FamAut_exists_restrict
import Theorems.hex_9a.hex_fe.Thm_GlobalTheory_FamAut_geomAt_iff
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ad.hex_49.Thm_GlobalTheory_LamPull_exists_isSquare
import Theorems.hex_8f.hex_43.Thm_GlobalTheory_LamPull_isSquare_unique
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_LamPull_lam_pull
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_5f.hex_fe.Thm_GlobalTheory_LevCover_exists_spMap
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_66.hex_7f.Thm_GlobalTheory_LevelFibre_exists_ptEquiv
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_a7.hex_0b.Thm_GlobalTheory_LevelFibre_sub_eq_one
import Theorems.hex_a7.hex_59.Thm_GlobalTheory_LevelFibre_unit_left
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_67.hex_a8.Thm_GlobalTheory_ModelTypings_RZ_eq
import Theorems.hex_d4.hex_e3.Thm_GlobalTheory_ModelTypings_hasTheta_of_pushInvertible
import Theorems.hex_90.hex_c1.Thm_GlobalTheory_ModelTypings_incl_incl
import Theorems.hex_52.hex_f7.Thm_GlobalTheory_ModelTypings_isQProjOver_incl
import Theorems.hex_e1.hex_aa.Thm_GlobalTheory_ModelTypings_sab_cancel
import Theorems.hex_cd.hex_58.Thm_GlobalTheory_ModelTypings_splitFib_of_splitFibres
import Theorems.hex_9b.hex_19.Thm_GlobalTheory_Models_RZ_rt_coe
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_52.hex_46.Thm_GlobalTheory_ObjComp_sec_comp
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_ObjPull_secPull_left
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_18.hex_cc.Thm_GlobalTheory_PolPull_pol_pull_of_relAmple_local
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_83.Thm_GlobalTheory_SiegelDataPull_isSquare_comp
import Theorems.hex_68.hex_73.Thm_GlobalTheory_SiegelDataPull_siegData_pull
import Theorems.hex_c6.hex_f0.Thm_GlobalTheory_SiegelPullComp_iso_pull
import Theorems.hex_c5.hex_ef.Thm_GlobalTheory_SiegelPullComp_iso_pull_pull
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_SiegelPull_secPull_left
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_SqZero_exists_spMap
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_WeilMul_exists_restrict
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_52.hex_da.Thm_GlobalTheory_fullObj_pull
import Theorems.hex_34.hex_13.Thm_GlobalTheory_fullObj_rigid
import Theorems.hex_37.hex_df.Thm_GlobalTheory_genericPoints_subset_range_of_isDominant
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_7d.hex_3d.Thm_P2M_GlobalTheory_ModelTypings_sabCmp___252618407727
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.Models GlobalTheory.IndefiniteRowSideFullHecke.FullLevelModel
noncomputable section
namespace GlobalTheory.ModelTypings
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H}
def fullPull {N : ℕ} {B : Type} [CommRing B] {ρ ζ : B} {S S' : Scheme.{0}} {s : S ⟶ Sp B}
    (o : IndefiniteRowSideFullHecke.FullLevelModel.FullObj D N ρ ζ s) {f : S' ⟶ S} {t' : SAB H S'} (m : SABMap t' o.t f)
    (lv : D.La → (𝟙_ (Over S') ⟶ t'.G)) (hlv : ∀ a, (lv a).left ≫ m.φ = f ≫ (o.lev a).left) {s' : S' ⟶ Sp B}
    (hs : f ≫ s = s') : IndefiniteRowSideFullHecke.FullLevelModel.FullObj D N ρ ζ s' :=
  have hlv' : ∀ a, lv a = GlobalTheory.ObjPull.secPull m.cart (o.lev a) := fun a => by
    apply Over.OverMorphism.ext
    apply m.cart.1.hom_ext
    · exact (hlv a).trans (GlobalTheory.ObjPull.secPull_left m.cart _).symm
    · rw [Over.w, Over.w]
  have hL : LBIso t'.PP.L (o.t.PP.L.pull m.cm.F) := by
    obtain ⟨w, hw, -⟩ := m.lin
    exact ⟨w, hw⟩
  have hpr := o.proper
  have hp := GlobalTheory.PolPull.pol_pull_of_relAmple_local GlobalTheory.AmpleLocal.relAmple_of_locally
    S S' o.t.G t'.G f m.cm.F o.t.PP.L t'.PP.L o.t.PP.isLB t'.PP.isLB
    (AbelianSchemeGerms.isAbelianScheme_of_proper o.t.G o.t.semi) m.cart hL
  { t := t'
    proper := MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 hpr
    ample := hp.2.1 o.ample
    ktriv := hp.2.2 o.ktriv
    lev := lv
    lev_add := fun a c => by rw [hlv', hlv', hlv', o.lev_add, map_mul]
    lev_lin := fun c a => by
      apply Over.OverMorphism.ext
      apply m.cart.1.hom_ext
      · refine (hlv _).trans ?_
        rw [o.lev_lin, Over.comp_left, Over.comp_left, Category.assoc, m.act, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (hlv a).symm
      · rw [Over.w, Over.w]
    lev_ker := fun a => by rw [hlv', o.lev_ker a, map_one]
    geom := fun k _ _ x β z hx hz => by
      obtain ⟨h₁, h₂, h₃⟩ := o.geom k (x ≫ f) β z (by rw [Category.assoc, hs, hx]) hz
      obtain ⟨e, he⟩ := LevelFibre.exists_ptEquiv m.cart x _ rfl
      have hl : ∀ a, e (toUnit _ ≫ lv a) = toUnit _ ≫ o.lev a := fun a => by
        apply Over.OverMorphism.ext
        rw [he, LevelFibre.unit_left, LevelFibre.unit_left, Category.assoc, Category.assoc]
        exact congrArg _ (hlv a)
      refine ⟨fun a => by rw [← h₁, ← hl, map_eq_one_iff e e.injective], fun g hg => ?_, fun a b => ?_⟩
      · obtain ⟨a, ha⟩ := h₂ (e g) (by rw [← map_pow, hg, map_one])
        exact ⟨a, e.injective ((hl a).trans ha)⟩
      · refine (weilIs_grpPullback_of_comm _ _ _ _ f m.φ _ _ o.t.PP.isLB t'.PP.isLB m.cart hL
          (Over.mk x) N _ _ (e _) (e _) _ (he _) (he _)).2 ?_
        rw [hl, hl]
        exact h₃ a b
    geom0 := fun k _ _ _ x β hx =>
      (FamAut.geomAt_iff m hlv x _ _).2 (o.geom0 k (x ≫ f) β (by rw [Category.assoc, hs, hx])) }
abbrev inc (H : Host E) (S A : ℕ) : RZ H S A →+* oRing H A S := Subring.inclusion (RZ_eq H S A).le
abbrev inc' (H : Host E) (S A : ℕ) : oRing H A S →+* RZ H S A := Subring.inclusion (RZ_eq H S A).symm.le
instance (S A : ℕ) : IsIso (spMap (inc H S A)) := isIso_incl (RZ_eq H S A)
instance (S A : ℕ) : IsIso (spMap (inc' H S A)) := isIso_incl (RZ_eq H S A).symm
theorem isInc_incl {R R' : Subring ℂ} (h : R ≤ R') : IsInc R.subtype R'.subtype (Subring.inclusion h) := fun _ => rfl
theorem isInc_comp {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : R →+* ℂ} {i' : R' →+* ℂ}
    {i'' : R'' →+* ℂ} {a : R →+* R'} {b : R' →+* R''} (hb : IsInc i' i'' b) (ha : IsInc i i' a) :
    IsInc i i'' (b.comp a) := fun x => (hb _).trans (ha x)
theorem isInc_unique {R R' : Type} [CommRing R] [CommRing R'] {i : R →+* ℂ} {i' : R' →+* ℂ} {a b : R →+* R'}
    (hi : Function.Injective i') (ha : IsInc i i' a) (hb : IsInc i i' b) : a = b :=
  RingHom.ext fun x => hi ((ha x).trans (hb x).symm)
theorem oRt_coe (N c : ℕ) : ((oRt H N c : oRing H N c) : ℂ) = H.rt0 := by
  show (2 : ℂ) * ((1 + H.rt0) / 2) - 1 = H.rt0
  ring
theorem inc'_rt (S A : ℕ) : inc' H S A (oRt H A S) = RZ.rt H S A :=
  Subtype.ext ((Subring.coe_inclusion (RZ_eq H S A).symm.le (oRt H A S)).trans
    ((oRt_coe (H := H) A S).trans (RZ.rt_coe (H := H) S A).symm))
theorem inc'_ze (S A : ℕ) : inc' H S A (oZeta H A S) = RZ.ze H S A :=
  Subtype.ext (Subring.coe_inclusion (RZ_eq H S A).symm.le (oZeta H A S))
theorem fullObj_of_second_typing {n N : ℕ} {S : Scheme.{0}} {s : S ⟶ Sp (oRing H N n)}
    (o : IndefiniteRowSideFullHecke.FullLevelModel.FullObj D N (oRt H N n) (oZeta H N n) s) :
    Models.FullObj D (s ≫ spMap (inc H n N)) o.t o.lev := by
  refine ⟨o.proper, o.ample, o.ktriv, o.lev_add, o.lev_ker, fun k _ _ _ x β hx => ?_⟩
  have h := o.geom0 k x (β.comp (inc' H n N)) (by
    rw [spMap_comp, ← hx, Category.assoc, Category.assoc, incl_incl (RZ_eq H n N), Category.comp_id])
  rwa [RingHom.comp_apply, RingHom.comp_apply, inc'_rt, inc'_ze] at h
theorem siegData_congr {T : Scheme.{0}} {O O' : Type} [CommRing O] [CommRing O'] {sT : T ⟶ Sp O} {sT' : T ⟶ Sp O'}
    {t : SAB H T} {lev : D.La → (𝟙_ (Over T) ⟶ t.G)} {g p N : ℕ} {Ag : SiegelFamily g p N} {z : ZP p N →+* O}
    {z' : ZP p N →+* O'} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La} {w : T ⟶ pullback Ag.s (spMap z)}
    {w' : T ⟶ pullback Ag.s (spMap z')} (h : SiegData sT' t lev Ag z' bas w') (e : sT' ≫ spMap z' = sT ≫ spMap z)
    (h₁ : w ≫ pullback.fst _ _ = w' ≫ pullback.fst _ _) (h₂ : w ≫ pullback.snd _ _ = sT) :
    SiegData sT t lev Ag z bas w := by
  obtain ⟨o, φ, φ₂, a₁, a₂, a₃, a₄, -, a₅⟩ := h
  unfold SiegData
  rw [h₁]
  generalize sT' ≫ spMap z' = q at e o φ φ₂ a₁ a₂ a₃ a₄ a₅
  subst e
  exact ⟨o, φ, φ₂, a₁, a₂, a₃, a₄, h₂, a₅⟩
def SiegelClauseFullLevel {N n : ℕ} {XX : Scheme.{0}} (w : XX ⟶ Sp (oRing H N n))
    (oX : IndefiniteRowSideFullHecke.FullLevelModel.FullObj D N (oRt H N n) (oZeta H N n) w) : Prop :=
  ∀ (p : ℕ) (hn : n.Coprime p), p.Prime →
    ∃ (Ag : SiegelFamily (gDim D) p N) (bas : (Fin (gDim D) ⊕ Fin (gDim D) → ℤ) ≃ₗ[ℤ] D.La)
      (cl : pullback w (spMap (Subring.inclusion (oRing_le_oLoc (H := H) p N n hn))) ⟶
        pullback Ag.s (spMap (Subring.inclusion (ZP_le_oLoc (H := H) p N))))
      (o : SiegPre (gDim D) N (zetaZP p N)
        (pullback.snd w (spMap (Subring.inclusion (oRing_le_oLoc (H := H) p N n hn))) ≫
          spMap (Subring.inclusion (ZP_le_oLoc (H := H) p N))))
      (φ : o.A.left ⟶ oX.t.G.left) (φ₂ : (G2 o.A).left ⟶ (G2 oX.t.G).left),
      (∀ a b, D.EF (bas a) (bas b) = omegaStd a b) ∧
      IsGrpPullback o.A oX.t.G (pullback.fst _ _) φ ∧ IsSquare φ φ₂ ∧
      LBIso o.P ((abelian₂ oX.t.G oX.t.PP.L).pull φ₂) ∧
      (∀ a, (o.lev a).left ≫ φ = pullback.fst _ _ ≫ (oX.lev (bas a)).left) ∧
      cl ≫ pullback.snd _ _ = pullback.snd _ _ ∧ SiegPB o Ag.univ (cl ≫ pullback.fst _ _) ∧
      IsFinite cl ∧ FormallyUnramified cl
open GlobalTheory.SiegelPullComp in

theorem ident_iff {g N : ℕ} {B : Type} [CommRing B] {ζ : B} {T X : Scheme.{0}} {s : T ⟶ Sp B} (o : SiegPre g N ζ s)
    {f : T ⟶ X} {t : SAB H X} {t' : SAB H T} (ν : SABMap t' t f) {κ : Type} (σ : κ → (𝟙_ (Over T) ⟶ o.A))
    (lev : κ → (𝟙_ (Over X) ⟶ t.G)) (lv : κ → (𝟙_ (Over T) ⟶ t'.G)) (h : ∀ x, (lv x).left ≫ ν.φ = f ≫ (lev x).left) :
    (∃ (φ : o.A.left ⟶ t'.G.left) (φ₂ : (G2 o.A).left ⟶ (G2 t'.G).left), IsGrpPullback o.A t'.G (𝟙 T) φ ∧
      IsSquare φ φ₂ ∧ LBIso o.P ((abelian₂ t'.G t'.PP.L).pull φ₂) ∧ ∀ u, (σ u).left ≫ φ = (lv u).left) ↔
    ∃ (φ : o.A.left ⟶ t.G.left) (φ₂ : (G2 o.A).left ⟶ (G2 t.G).left), IsGrpPullback o.A t.G f φ ∧
      IsSquare φ φ₂ ∧ LBIso o.P ((abelian₂ t.G t.PP.L).pull φ₂) ∧ ∀ u, (σ u).left ≫ φ = f ≫ (lev u).left := by
  have hp := ν.cart.1
  obtain ⟨ν₂, hν₂⟩ : ∃ ν₂ : (G2 t'.G).left ⟶ (G2 t.G).left, Geo.Tor.IsSquare ν.φ ν₂ :=
    ⟨_, GlobalTheory.LamPull.exists_isSquare hp.w⟩
  have hlam := (GlobalTheory.LamPull.lam_pull E H X T t t' f).2 ν ν₂ hν₂
  have hL : (abelian₂ t.G t.PP.L).IsLB := DVR.linComb_isLB _ t.PP.isLB _ _
  have hL' : (abelian₂ t'.G t'.PP.L).IsLB := DVR.linComb_isLB _ t'.PP.isLB _ _
  have hiso : ∀ F₂ : (G2 o.A).left ⟶ (G2 t'.G).left,
      LBIso ((abelian₂ t'.G t'.PP.L).pull F₂) ((abelian₂ t.G t.PP.L).pull (F₂ ≫ ν₂)) := fun F₂ =>
    (iso_pull F₂ hlam).trans (pull_isLB hL' _) (pull_isLB (pull_isLB hL _) _) (pull_isLB hL _) (iso_pull_pull hL ν₂ F₂)
  constructor
  · rintro ⟨F, F₂, h₁, h₂, h₃, h₄⟩
    refine ⟨F ≫ ν.φ, F₂ ≫ ν₂, (h₁.comp ν.cart).congr (Category.id_comp _) rfl, SiegelDataPull.isSquare_comp h₂ hν₂,
      h₃.trans o.isLB (pull_isLB hL' _) (pull_isLB hL _) (hiso F₂), fun u => ?_⟩
    rw [← Category.assoc, h₄]
    exact h u
  · rintro ⟨φ, φ₂, h₁, h₂, h₃, h₄⟩
    let F : o.A.left ⟶ t'.G.left := hp.lift φ (o.A.hom ≫ 𝟙 T) (by rw [Category.comp_id]; exact h₁.1.w)
    have hF : F ≫ ν.φ = φ := hp.lift_fst _ _ _
    have hFw : F ≫ t'.G.hom = o.A.hom ≫ 𝟙 T := hp.lift_snd _ _ _
    obtain ⟨F₂, hF₂⟩ : ∃ F₂ : (G2 o.A).left ⟶ (G2 t'.G).left, Geo.Tor.IsSquare F F₂ :=
      ⟨_, GlobalTheory.LamPull.exists_isSquare hFw⟩
    have e₂ : φ₂ = F₂ ≫ ν₂ := by
      refine GlobalTheory.LamPull.isSquare_unique (φ := φ) h₂ ?_
      have e := SiegelDataPull.isSquare_comp hF₂ hν₂
      rwa [hF] at e
    subst e₂
    refine ⟨F, F₂, ν.cart.cancel (h₁.congr (Category.id_comp _).symm hF.symm) hFw, hF₂,
      h₃.trans o.isLB (pull_isLB hL _) (pull_isLB hL' _) (hiso F₂).symm, fun u => ?_⟩
    apply hp.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF).trans ((h₄ u).trans (h u).symm))
    · have a₁ : (σ u).left ≫ o.A.hom = 𝟙 T := Over.w (σ u)
      have a₂ : (lv u).left ≫ t'.G.hom = 𝟙 T := Over.w (lv u)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hFw).trans ((Category.assoc _ _ _).symm.trans
        ((Category.comp_id _).trans (a₁.trans a₂.symm))))
theorem exists_fromLoc {p N n : ℕ} {O : Type} [CommRing O] {i : O →+* ℂ} (hi : Function.Injective i)
    {z : ZP p N →+* O} {b : RZ H n N →+* O} (hz : IsInc (ZP p N).subtype i z) (hb : IsInc (RZ H n N).subtype i b) :
    ∃ c : oLoc H p N →+* O, IsInc (oLoc H p N).subtype i c := by
  have hle : oLoc H p N ≤ i.range := by
    refine Subring.closure_le.2 ?_
    rintro x (rfl | hx)
    · exact ⟨_, hb ⟨_, Subring.subset_closure (Or.inl rfl)⟩⟩
    · exact ⟨_, hz ⟨_, Subring.subset_closure hx⟩⟩
  let e : O ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun x y h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun x =>
    congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hle x))⟩
theorem siegClause_iff {N n : ℕ} (hn : n.Prime) {XX : Scheme.{0}} (w : XX ⟶ Sp (oRing H N n))
    (oX : IndefiniteRowSideFullHecke.FullLevelModel.FullObj D N (oRt H N n) (oZeta H N n) w) :
    SiegClause D (w ≫ spMap (inc H n N)) oX.t oX.lev ↔ SiegelClauseFullLevel w oX := by
  have hpb : ∀ (p : ℕ) (hc : n.Coprime p), IsPullback (pullback.fst w (spMap (Subring.inclusion
      (oRing_le_oLoc (H := H) p N n hc)))) (pullback.snd _ _) (w ≫ spMap (inc H n N))
      (spMap ((Subring.inclusion (oRing_le_oLoc (H := H) p N n hc)).comp (inc H n N))) := fun p hc => by
    rw [spMap_comp]
    exact (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (spMap (inc H n N)))
      (by simp) (by simp) (by simp) (by simp)
  constructor
  · intro h p hc hp
    obtain ⟨Ag, bas, hbas, h⟩ := h p hp (by
      rintro rfl
      exact hp.one_lt.ne' (Nat.coprime_self _ |>.1 hc))
    obtain ⟨t₀, ν₀, lv, hlv⟩ := (fullObj_pull E H D n N _ _ (w ≫ spMap (inc H n N)) oX.t oX.lev (pullback.fst w
      (spMap (Subring.inclusion (oRing_le_oLoc (H := H) p N n hc))))).1
    obtain ⟨cl, ⟨o, φ, φ₂, a₁, a₂, a₃, a₄, a₅, a₆⟩, hf, hu⟩ := h (oLoc H p N) (oLoc H p N).subtype
      (Subring.inclusion (ZP_le_oLoc (H := H) p N)) _ Subtype.val_injective (isInc_incl _)
      (isInc_comp (isInc_incl _) (isInc_incl _)) _ _ _ t₀ ν₀ lv
      (hpb p hc) hlv
    obtain ⟨ψ, ψ₂, b₁, b₂, b₃, b₄⟩ := (ident_iff o ν₀ o.lev (fun u => oX.lev (bas u)) (fun u => lv (bas u))
      fun u => hlv _).1 ⟨φ, φ₂, a₁, a₂, a₃, a₄⟩
    exact ⟨Ag, bas, cl, o, ψ, ψ₂, hbas, b₁, b₂, b₃, b₄, a₅, a₆, hf, hu⟩
  · intro h p hp hpn
    have hc : n.Coprime p := (Nat.coprime_primes hn hp).2 hpn.symm
    obtain ⟨Ag, bas, cl, o, ψ, ψ₂, hbas, b₁, b₂, b₃, b₄, a₅, a₆, hf, hu⟩ := h p hc hp
    refine ⟨Ag, bas, hbas, fun O _ i z b hi hz hb T sT f tT ν levT hT hlevT => ?_⟩
    obtain ⟨t₀, ν₀, lv, hlv⟩ := (fullObj_pull E H D n N _ _ (w ≫ spMap (inc H n N)) oX.t oX.lev (pullback.fst w
      (spMap (Subring.inclusion (oRing_le_oLoc (H := H) p N n hc))))).1
    obtain ⟨φ, φ₂, a₁, a₂, a₃, a₄⟩ := (ident_iff o ν₀ o.lev (fun u => oX.lev (bas u)) (fun u => lv (bas u))
      fun u => hlv _).2 ⟨ψ, ψ₂, b₁, b₂, b₃, b₄⟩
    have h₀ : SiegData _ t₀ lv Ag _ bas cl := ⟨o, φ, φ₂, a₁, a₂, a₃, a₄, a₅, a₆⟩
    obtain ⟨c, hci⟩ := exists_fromLoc hi hz hb
    have hcb : c.comp ((Subring.inclusion (oRing_le_oLoc (H := H) p N n hc)).comp (inc H n N)) = b :=
      isInc_unique hi (isInc_comp hci (isInc_comp (isInc_incl _) (isInc_incl _))) hb
    have hcz : c.comp (Subring.inclusion (ZP_le_oLoc (H := H) p N)) = z :=
      isInc_unique hi (isInc_comp hci (isInc_incl _)) hz
    have hP := hpb p hc
    subst hcb hcz
    rw [spMap_comp] at hT
    let g := hP.lift f (sT ≫ spMap c) (hT.w.trans (Category.assoc _ _ _).symm)
    have g₁ : g ≫ pullback.fst _ _ = f := hP.lift_fst _ _ _
    have g₂ : g ≫ pullback.snd _ _ = sT ≫ spMap c := hP.lift_snd _ _ _
    have hg : IsPullback g sT (pullback.snd _ _) (spMap c) := IsPullback.of_right (by rw [g₁]; exact hT) g₂ hP
    obtain ⟨mu, hmu⟩ := sab_cancel ν₀ ν g₁
    have h₁ := SiegelDataPull.siegData_pull E H D _ _ _ _ g t₀ tT mu lv levT _ p N Ag _ bas cl (fun x =>
      ObjComp.sec_cancel ν₀.cart.1 mu.cart.1.w (Over.w _) (Over.w _) (hlv x)
        ((congrArg (_ ≫ ·) hmu.symm).trans ((hlevT x).trans (congrArg (· ≫ _) g₁.symm)))) h₀
    have e : (g ≫ pullback.snd _ _) ≫ spMap (Subring.inclusion (ZP_le_oLoc (H := H) p N)) =
        sT ≫ spMap (c.comp (Subring.inclusion (ZP_le_oLoc (H := H) p N))) := by
      rw [g₂, spMap_comp, Category.assoc]
    have e' : ((g ≫ cl) ≫ pullback.fst _ _) ≫ Ag.s = sT ≫ spMap (c.comp (Subring.inclusion (ZP_le_oLoc (H := H) p N))) := by
      rw [← e, Category.assoc, pullback.condition, Category.assoc, reassoc_of% a₅, Category.assoc]
    let q : pullback Ag.s (spMap (c.comp (Subring.inclusion (ZP_le_oLoc (H := H) p N)))) ⟶
        pullback Ag.s (spMap (Subring.inclusion (ZP_le_oLoc (H := H) p N))) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap c) (by
        rw [pullback.condition, spMap_comp, Category.assoc])
    have hq : IsPullback q (pullback.snd _ _) (pullback.snd _ _) (spMap c) := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
      rw [pullback.lift_fst, ← spMap_comp]
      exact IsPullback.of_hasPullback _ _
    have hw : IsPullback g (pullback.lift _ _ e') cl q := by
      refine IsPullback.of_bot ?_ ?_ hq
      · rw [pullback.lift_snd, a₅]
        exact hg
      · apply pullback.hom_ext
        · simp [q]
        · simp [q, a₅, g₂]
    exact ⟨pullback.lift _ _ e', siegData_congr h₁ e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
      MorphismProperty.of_isPullback (P := @IsFinite) hw hf,
      MorphismProperty.of_isPullback (P := @FormallyUnramified) hw hu⟩
structure Fam {N n : ℕ} (Z : FullPre D N n) where
  XX : Scheme.{0}
  w : XX ⟶ Sp (oRing H N n)
  oX : IndefiniteRowSideFullHecke.FullLevelModel.FullObj D N (oRt H N n) (oZeta H N n) w
  u : Z.U.toScheme ⟶ XX
  fm : FullMap Z.ab oX u
  W : XX.Opens
  red : IsReduced XX
  flat : Flat w
  overB : u ≫ w = Z.U.ι ≫ Z.s
  fin : IsFinite u
  surj : Surjective u
  iso : IsIso (u ∣_ W)
  gen : ∀ x : XX, CharZero (XX.residueField x) → x ∈ W
  sieg : SiegelClauseFullLevel w oX
theorem charZero_of_bot {R : Type} [CommRing R] [CharZero R] {X : Scheme.{0}} (s : X ⟶ Sp R) (x : X)
    (hx : (s x).asIdeal = ⊥) : CharZero (X.residueField x) := by
  obtain ⟨φ, hφ⟩ := LevelFibre.exists_spMap (A := R) (B := X.residueField x) (X.fromSpecResidueField x ≫ s)
  refine charZero_of_injective_ringHom (f := φ) ((RingHom.injective_iff_ker_eq_bot _).2 ?_)
  let y : Sp (X.residueField x) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))
  have h : spMap φ y = s x := by
    exact (congrArg (fun q => q y) hφ).symm.trans (congrArg s (Scheme.fromSpecResidueField_apply x y))
  rw [← h] at hx
  exact hx
theorem charZero_residueField {k : Type} [Field k] [CharZero k] {S : Scheme.{0}} (s : S ⟶ Sp k) (p : S) :
    CharZero (S.residueField p) := by
  obtain ⟨φ, -⟩ := Spec.map_surjective (S.fromSpecResidueField p ≫ s)
  exact charZero_of_injective_ringHom (R := k) φ.hom.injective
theorem isReduced_moduli {l : Level H} (Xo : Moduli D l) : IsReduced Xo.X := by
  have := Xo.smooth
  exact (isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ Xo.s
    (SmoothOfRelativeDimension.smooth D.dim Xo.s)).1
theorem isInc_toKA (l : Level H) {N : ℕ} (h : zeta N ∈ KA l) (c : ℕ) :
    IsInc (oRing H N c).subtype (KA l).val.toRingHom (toKA l h c) := fun _ => rfl
theorem toKA_injective (l : Level H) {N : ℕ} (h : zeta N ∈ KA l) (c : ℕ) : Function.Injective (toKA l h c) :=
  fun x y e => Subtype.ext ((isInc_toKA l h c x).symm.trans ((congrArg Subtype.val e).trans (isInc_toKA l h c y)))
theorem incl_incl_apply {R R' : Subring ℂ} (h : R ≤ R') (h' : R' ≤ R) (x : R') :
    Subring.inclusion h (Subring.inclusion h' x) = x := rfl
theorem exists_sigma (l : Level H) {N : ℕ} (h : l.A = N) (n : ℕ) (hz : zeta N ∈ KA l) (σ : KA l ≃+* KA l)
    (hσ : σ (baseKA l).ρ = (baseKA l).ρ) : ∃ (σ₀ : oRing H N n ≃+* oRing H N n) (ν : ℕ),
      (toKA l hz n).comp σ₀.toRingHom = σ.toRingHom.comp (toKA l hz n) ∧ σ₀ (oW H N n) = oW H N n ∧
      σ₀ (oZeta H N n) = oZeta H N n ^ ν := by
  subst h
  have hβ := isInc_comp (isInc_toKA l hz n) (isInc_incl (RZ_eq H n l.A).le)
  have hinj := toKA_injective l hz n
  have key : ∀ σ : KA l →+* KA l, σ (baseKA l).ρ = (baseKA l).ρ →
      ∃ τ : oRing H l.A n →+* oRing H l.A n, ∀ x, toKA l hz n (τ x) = σ (toKA l hz n x) := fun σ hσ => by
    obtain ⟨τ, hτ⟩ := FamAut.exists_restrict l n _ hβ σ hσ
    refine ⟨(inc H n l.A).comp (τ.comp (inc' H n l.A)), fun x => ?_⟩
    have h := RingHom.congr_fun hτ (inc' H n l.A x)
    simp only [RingHom.comp_apply] at h ⊢
    rwa [incl_incl_apply] at h
  obtain ⟨τ, hτ⟩ := key σ.toRingHom hσ
  obtain ⟨τ', hτ'⟩ := key σ.symm.toRingHom (σ.symm_apply_eq.2 hσ.symm)
  have : NeZero l.A := ⟨l.A_pos.ne'⟩
  obtain ⟨i, -, hi⟩ := (baseKA l).ζ_prim.eq_pow_of_pow_eq_one (ξ := σ (baseKA l).ζ)
    (by rw [← map_pow, (baseKA l).ζ_prim.pow_eq_one, map_one])
  have hζ : toKA l hz n (oZeta H l.A n) = (baseKA l).ζ := Subtype.ext (isInc_toKA l hz n (oZeta H l.A n))
  have hw : toKA l hz n (oW H l.A n) = (1 + (baseKA l).ρ) / 2 := by
    have h2 : ((2 : KA l) : ℂ) = 2 := map_ofNat (KA l).val 2
    refine Subtype.ext ((isInc_toKA l hz n (oW H l.A n)).trans ?_)
    simp [baseKA, h2, oW, w0C]
  refine ⟨RingEquiv.ofRingHom τ τ' (RingHom.ext fun x => hinj (by simp [hτ, hτ']))
    (RingHom.ext fun x => hinj (by simp [hτ, hτ'])), i, RingHom.ext hτ, hinj ((hτ _).trans ?_), hinj ((hτ _).trans ?_)⟩
  · rw [hw, map_div₀, map_add, map_one, map_ofNat]
    exact congrArg (fun x => (1 + x) / 2) hσ
  · rw [map_pow, hζ]
    exact hi.symm
theorem isSimMod_of_levels {Q k : Type} [Group Q] [Field k] {N ν : ℕ} {P : D.La → Q} (hP : ∀ a c, P (a + c) = P a * P c)
    (g : D.La →ₗ[𝓞 E] D.La) {e : Q → Q → kˣ → Prop} (he : ∀ x y c c', e x y c → e x y c' → c = c') {z : kˣ}
    (hz : IsPrimitiveRoot z N) (h₁ : ∀ a, P a = 1 ↔ ∃ b, a = N • b) (h₂ : ∀ a, P (g a) = 1 ↔ ∃ b, a = N • b)
    (h₃ : ∀ a, ∃ c, P (g c) = P a) (h₄ : ∀ a b, e (P a) (P b) (z ^ D.EF a b))
    (h₅ : ∀ a b, e (P (g a)) (P (g b)) ((z ^ ν) ^ D.EF a b)) : IsSimMod D N g ν := by
  refine ⟨?_, fun a b => ?_⟩
  · have := D.proj
    let K : Submodule (𝓞 E) D.La := LinearMap.range (N • (LinearMap.id : D.La →ₗ[𝓞 E] D.La))
    have hK : ∀ x, x ∈ K ↔ D.ModN N x := fun x => exists_congr fun b => eq_comm
    obtain ⟨gi, hgi⟩ := Module.projective_lifting_property (K.mkQ ∘ₗ g) K.mkQ fun y => by
      obtain ⟨a, rfl⟩ := K.mkQ_surjective y
      obtain ⟨c, hc⟩ := h₃ a
      exact ⟨c, (Submodule.Quotient.eq K).2 ((hK _).2 ((h₁ _).1 (LevelFibre.sub_eq_one _ hP hc)))⟩
    have hr : ∀ a, D.ModN N (g (gi a) - a) := fun a =>
      (hK _).1 ((Submodule.Quotient.eq K).1 (LinearMap.congr_fun hgi a))
    refine ⟨gi, fun a => ⟨(h₂ _).1 ((h₁ _).2 ?_), hr a⟩⟩
    rw [map_sub]
    exact hr _
  · have h := he _ _ _ _ (h₄ (g a) (g b)) (h₅ a b)
    rw [← hz.zpow_eq_one_iff_dvd, zpow_sub, h, zpow_mul, zpow_natCast, mul_inv_cancel]
theorem exists_finite_open {Z X B B₁ F : Scheme.{0}} (U : Z.Opens) (s : Z ⟶ B) (i : B ⟶ B₁) [IsIso i] (b : F ⟶ B)
    (e : X ⟶ pullback (U.ι ≫ s) b) [IsFinite e] [Surjective e] {b₁ : F ⟶ B₁} (hb : b₁ = b ≫ i) :
    ∃ f : X ⟶ (pullback.fst (s ≫ i) b₁ ⁻¹ᵁ U).toScheme, IsFinite f ∧ Surjective f ∧
      f ≫ (pullback.fst (s ≫ i) b₁ ⁻¹ᵁ U).ι ≫ pullback.fst _ _ = e ≫ pullback.fst _ _ ≫ U.ι ∧
      f ≫ (pullback.fst (s ≫ i) b₁ ⁻¹ᵁ U).ι ≫ pullback.snd _ _ = e ≫ pullback.snd _ _ := by
  subst hb
  have h₁ := (isPullback_morphismRestrict (pullback.fst (s ≫ i) (b ≫ i)) U).paste_vert
    (IsPullback.of_hasPullback (s ≫ i) (b ≫ i))
  have h₂ : IsPullback (pullback.fst (U.ι ≫ s) b) (pullback.snd _ _) (U.ι ≫ s ≫ i) (b ≫ i) :=
    (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso i)
      (by simp) (by simp) (by simp) (by simp)
  refine ⟨e ≫ (h₂.isoIsPullback _ _ h₁).hom, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← morphismRestrict_ι, Category.assoc, IsPullback.isoIsPullback_hom_fst_assoc]
  · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd]
variable {Xo : ∀ l : Level H, Moduli D l} {n J : ℕ}
theorem three_le (Z : FullModel Xo n J) : 3 ≤ n ^ J := by
  have h2 := Z.aux.prime.two_le
  obtain ⟨c, hc⟩ := Z.aux.odd
  exact le_trans (by omega) (Nat.le_self_pow (by have := Z.J_pos; omega) n)
theorem eq_of_level (Z : FullModel Xo n J) {S : Scheme.{0}} (hr : IsReduced S)
    (hc : ∀ x : S, CharZero (S.residueField x)) {t : SAB H S} (lv : D.La → (𝟙_ (Over S) ⟶ t.G))
    {a a' : S ⟶ Z.U.toScheme} (ν : SABMap t Z.ab.t a) (ν' : SABMap t Z.ab.t a')
    (h : ∀ x, (lv x).left ≫ ν.φ = a ≫ (Z.ab.lev x).left) (h' : ∀ x, (lv x).left ≫ ν'.φ = a' ≫ (Z.ab.lev x).left)
    (hs : a ≫ Z.U.ι ≫ Z.s = a' ≫ Z.U.ι ≫ Z.s) : a = a' ∧ ν.φ = ν'.φ := by
  obtain rfl : a = a' := (Z.univ S _ hr hc (fullPull Z.ab ν lv h rfl)).unique ⟨rfl, ⟨⟨ν, h⟩⟩⟩ ⟨hs.symm, ⟨⟨ν', h'⟩⟩⟩
  exact ⟨rfl, fullObj_rigid allSixLaws.1 E H D n _ _ _ _ _ _ _ a ν ν' lv (three_le Z) Z.aux.odd.pow
    (fullObj_of_second_typing Z.ab) hr hc h h'⟩
theorem exists_sym (Z : FullModel Xo n J) (l : Level H) (h : l.A = n ^ J) (r : (Xo l).X ≅ (Xo l).X)
    (ν : SABMap (Xo l).univ.t (Xo l).univ.t r.hom) (g : D.La →ₗ[𝓞 E] D.La) (σ : KA l ≃+* KA l)
    (hσ : σ (baseKA l).ρ = (baseKA l).ρ) (hr : r.hom ≫ (Xo l).s = (Xo l).s ≫ spMap σ.toRingHom)
    (hν : ∀ x, ((Xo l).univ.etaA (g x)).left ≫ ν.φ = r.hom ≫ ((Xo l).univ.etaA x).left) :
    ∃ ρ : Z.X ≅ Z.X, (Z.cover l h ≫ Z.U.ι) ≫ ρ.hom = r.hom ≫ Z.cover l h ≫ Z.U.ι := by
  rcases isEmpty_or_nonempty (Xo l).X with hX | ⟨⟨p⟩⟩
  · exact ⟨Iso.refl _, (isInitialOfIsEmpty (X := (Xo l).X)).hom_ext _ _⟩
  obtain ⟨σ₀, i, hσ₀, hw, hζ⟩ := exists_sigma l h n (zeta_mem_of_eq l h) σ hσ
  have hlv : ∀ x, ((Xo l).univ.etaA (g x)).left ≫ (sabCmp ν (Z.coverM l h)).φ =
      (r.hom ≫ Z.cover l h) ≫ (Z.ab.lev x).left := fun x => by
    rw [sabCmp_φ]
    exact ObjComp.sec_comp (Z.cover_lev l h x) (hν x)
  have hbase : (r.hom ≫ Z.cover l h) ≫ Z.U.ι ≫ Z.s =
      (Xo l).s ≫ spMap (toKA l (zeta_mem_of_eq l h) n) ≫ spMap σ₀.toRingHom := by
    rw [Category.assoc, Z.cover_over, reassoc_of% hr, ← spMap_comp, ← spMap_comp, hσ₀]
  have hsim : IsSimMod D (n ^ J) g i := by
    let k := AlgebraicClosure ((Xo l).X.residueField p)
    obtain ⟨y⟩ : Nonempty (Sp k ⟶ (Xo l).X) :=
      ⟨spMap (algebraMap ((Xo l).X.residueField p) k) ≫ (Xo l).X.fromSpecResidueField p⟩
    obtain ⟨c, hc⟩ := LevelFibre.exists_spMap (y ≫ (Xo l).s)
    have hpos : 0 < n ^ J := h ▸ l.A_pos
    have hprim : IsPrimitiveRoot (c (toKA l (zeta_mem_of_eq l h) n (oZeta H (n ^ J) n))) (n ^ J) :=
      (IsPrimitiveRoot.of_map_of_injective (f := (KA l).val.toRingHom)
        (Complex.isPrimitiveRoot_exp _ hpos.ne') Subtype.val_injective).map_of_injective c.injective
    obtain ⟨z, hz⟩ := hprim.isUnit hpos.ne'
    obtain ⟨a₁, -, a₃⟩ := (fullPull Z.ab (Z.coverM l h) _ (Z.cover_lev l h) (Z.cover_over l h)).geom k y
      (c.comp (toKA l (zeta_mem_of_eq l h) n)) z (by rw [spMap_comp, ← hc, Category.assoc]) hz
    obtain ⟨b₁, b₂, b₃⟩ := (fullPull Z.ab (sabCmp ν (Z.coverM l h)) _ hlv hbase).geom k y
      ((c.comp (toKA l (zeta_mem_of_eq l h) n)).comp σ₀.toRingHom) (z ^ i)
      (by rw [spMap_comp, spMap_comp, ← hc, Category.assoc, Category.assoc])
      (by rw [Units.val_pow_eq_pow_val, hz, ← map_pow, ← map_pow, ← hζ]; rfl)
    refine isSimMod_of_levels (P := fun a => toUnit (Over.mk y) ≫ (Xo l).univ.etaA a)
      (fun a c => by rw [(Xo l).univ.etaA_add, MonObj.comp_mul]) g
      (e := fun x x' u => Out.WeilIs (Xo l).univ.t.G (Xo l).univ.t.PP.L ((n ^ J : ℕ) : ℤ) x x' (unitOn u))
      (weilIs_unique_fieldPoint _ _ _ (Xo l).univ.t.PP.isLB k y _) (IsPrimitiveRoot.coe_units_iff.1 (hz ▸ hprim))
      a₁ b₁ (fun a => b₂ _ ?_) a₃ b₃
    have hadd : ∀ m : ℕ, (Xo l).univ.etaA (m • a) = (Xo l).univ.etaA a ^ m := fun m => by
      induction m with
      | zero => simpa using (Xo l).univ.etaA_ker 0
      | succ m ih => rw [succ_nsmul, (Xo l).univ.etaA_add, ih, pow_succ]
    show (toUnit (Over.mk y) ≫ (Xo l).univ.etaA a) ^ n ^ J = 1
    rw [← MonObj.comp_pow, ← hadd, ← h, (Xo l).univ.etaA_ker, MonObj.comp_one]
  obtain ⟨ρ, mu, ρU, h₁, h₂, h₃⟩ := Z.acts σ₀ g i hsim hw hζ
  obtain ⟨κ, hκ⟩ := sab_cancel Z.mU (sabCmp Z.mU mu) h₂
  rw [sabCmp_φ] at hκ
  have hmono : Mono Z.mU.φ := MorphismProperty.of_isPullback (P := .monomorphisms _) Z.mU.cart.1.flip
    (inferInstanceAs (Mono Z.U.ι))
  have hκl : ∀ x, (Z.ab.lev (g x)).left ≫ κ.φ = ρU ≫ (Z.ab.lev x).left := fun x => by
    rw [← cancel_mono Z.mU.φ, Category.assoc, ← hκ]
    exact (h₃ x).trans (Category.assoc _ _ _).symm
  have e := (eq_of_level Z (isReduced_moduli _) (charZero_residueField (Xo l).s) (fun x => (Xo l).univ.etaA (g x))
    (sabCmp (Z.coverM l h) κ) (sabCmp ν (Z.coverM l h)) (fun x => by
      rw [sabCmp_φ]
      exact ObjComp.sec_comp (hκl x) (Z.cover_lev l h (g x))) hlv (by
      rw [hbase, Category.assoc, reassoc_of% h₂, h₁, reassoc_of% Z.cover_over l h])).1
  exact ⟨ρ, by rw [Category.assoc, ← h₂, reassoc_of% e]⟩
def toTop (Z : FullModel Xo n J) (F : Fam Z.toFullPre) : Top Xo n (n ^ J) where
  Z := Z.X
  s := Z.s ≫ spMap (inc H n (n ^ J))
  normal := Z.normal
  proj := isProjOver_incl (RZ_eq H n _) Z.proj
  flat := by
    have := Z.flat
    infer_instance
  t := Z.t
  qproj := by
    rw [← Category.assoc]
    exact isQProjOver_incl (RZ_eq H n _) Z.qproj
  good := by
    refine ⟨⟨Z.U, Z.U_eq, ?_⟩, splitFib_of_splitFibres Z.toPModel Z.split, hasTheta_of_pushInvertible Z.theta⟩
    have := Z.ab.proper
    have hp := (isPullback_morphismRestrict Z.t.G.hom Z.U).flip
    rw [← hp.isoIsPullback_hom_snd _ _ Z.mU.cart.1]
    infer_instance
  ga := by
    have := projProper _ _ _ (isProjOver_incl (RZ_eq H n (n ^ J)) Z.proj)
    have := BaseRing.finiteType_RZ H n (n ^ J)
    have : IsNoetherianRing (RZ H n (n ^ J)) := Algebra.FiniteType.isNoetherianRing ℤ _
    have := LocallyOfFiniteType.isLocallyNoetherian (Z.s ≫ spMap (inc H n (n ^ J)))
    have : IsDominant Z.U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact Z.U_dense⟩
    rw [← Z.U_eq, ← Scheme.Opens.range_ι]
    exact genericPoints_subset_range_of_isDominant Z.U.ι
  a l h := Z.cover l h ≫ Z.U.ι
  m l h := sabCmp (Z.coverM l h) Z.mU
  fin l h β hβ := by
    obtain rfl : β = (toKA l (zeta_mem_of_eq l h) n).comp (inc H n (n ^ J)) :=
      isInc_unique Subtype.val_injective hβ (isInc_comp (isInc_toKA _ _ _) (isInc_incl _))
    obtain ⟨a₁, -, a₂⟩ := Z.cover_fet l h (pullback.lift _ _ (Z.cover_over l h)) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
    obtain ⟨f, b₁, b₂, b₃, b₄⟩ := exists_finite_open Z.U Z.s (spMap (inc H n (n ^ J))) _
      (pullback.lift _ _ (Z.cover_over l h)) (spMap_comp _ _)
    exact ⟨_, f, by rw [← Z.U_eq]; rfl, b₁, b₂, b₃.trans (pullback.lift_fst_assoc _ _ _ _),
      b₄.trans (pullback.lift_snd _ _ _)⟩
  compat l l' h h' r ν k hk hr hν := by
    have hk' : k.comp (toKA l (zeta_mem_of_eq l h) n) = toKA l' (zeta_mem_of_eq l' h') n :=
      isInc_unique Subtype.val_injective (isInc_comp hk (isInc_toKA _ _ _)) (isInc_toKA _ _ _)
    obtain ⟨e₁, e₂⟩ := eq_of_level Z (isReduced_moduli _) (charZero_residueField (Xo l').s) (Xo l').univ.etaA
      (sabCmp ν (Z.coverM l h)) (Z.coverM l' h') (fun x => by
        rw [sabCmp_φ]
        exact ObjComp.sec_comp (Z.cover_lev l h x) (hν x)) (Z.cover_lev l' h') (by
        rw [Category.assoc, Z.cover_over, Z.cover_over, reassoc_of% hr, ← spMap_comp, hk'])
    refine ⟨by rw [reassoc_of% e₁], ?_⟩
    rw [sabCmp_φ, sabCmp_φ, ← e₂, sabCmp_φ, Category.assoc]
  sym := exists_sym Z
  U := Z.U
  U_eq := Z.U_eq
  MM := F.XX
  sM := F.w ≫ spMap (inc H n (n ^ J))
  tM := F.oX.t
  lev := F.oX.lev
  MM_red := F.red
  MM_flat := by
    have := F.flat
    infer_instance
  MM_ab := F.oX.proper
  u := F.u
  u_over := by rw [reassoc_of% F.overB]
  u_fin := F.fin
  u_surj := F.surj
  u_gen := ⟨F.W, fun x hx => F.gen x (charZero_of_bot _ x hx), F.iso⟩
  tU := Z.ab.t
  mU := Z.mU
  mM := F.fm.toSABMap
  lev_eq l h a' x y ha hy := by
    obtain rfl : a' = Z.cover l h := by rwa [← cancel_mono Z.U.ι]
    have : Mono Z.mU.φ := MorphismProperty.of_isPullback (P := .monomorphisms _) Z.mU.cart.1.flip
      (inferInstanceAs (Mono Z.U.ι))
    obtain rfl : y = ((Xo l).univ.etaA x).left ≫ (Z.coverM l h).φ := by
      rw [← cancel_mono Z.mU.φ, hy, sabCmp_φ, Category.assoc]
    exact (congrArg (· ≫ _) (Z.cover_lev l h x)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (F.fm.lev x)))
  sieg := (siegClause_iff Z.aux.prime F.w F.oX).2 F.sieg
end GlobalTheory.ModelTypings
end


