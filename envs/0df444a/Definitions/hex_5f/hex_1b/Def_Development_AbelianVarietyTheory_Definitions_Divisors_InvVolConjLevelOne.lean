-- Prove2me | Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T04:42:44.006614+00:00
-- url     : https://prove2.me/theorems/5f1b642b-a375-52c1-875c-b097f1775829
-- title:
--   Inv Vol Conj Level One
-- statement:
--   Definitions and structural lemmas for Inv Vol Conj Level One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/InvVolConjLevelOne.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_ae.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MiddleNotMem
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_83.hex_29.Thm_GlobalTheory_AutFunCounterexample_embRel_existsUnique
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_8d.hex_19.Thm_GlobalTheory_AutFunCounterexample_gram_pull
import Theorems.hex_1f.hex_b3.Thm_GlobalTheory_AutFunCounterexample_split_gen
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_ChiGrid_colY_m
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_73.hex_0e.Thm_GlobalTheory_FunObj_wt_top_zero
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_35.Thm_GlobalTheory_SplitWeil_Model_exists_isUnitVol
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_SplitWeil_exists_isUnitVol
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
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
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
def finG (V : HSp D) : GfC V →* GL (Fin V.rank) (Lev.EAf D) := (Lev.finE V).comp (GfC V).subtype
def ratFin (V : HSp D) : Subgroup (GfC V) := ((GQ V).map (Lev.finE V)).comap (finG V)
abbrev FinCl (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) : Type :=
  DoubleCoset.Quotient (ratFin V : Set (GfC V)) (K.comap (finG V) : Set (GfC V))
def gamOrd (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (x : GfC V) : ℕ :=
  Nat.card {γ : ratFin V // finG V (x⁻¹ * γ * x) ∈ K}
def inBasis {n n' : ℕ} (h : n' = n) (β : GL (Fin n) (Lev.EAf D)) (w : Pl D.host.E) :
    GL (Fin n) (Lev.EAf D) →* GL (Fin n') (Kw w) :=
  ((reGL (finCongr h.symm)).toMonoidHom.comp (loc w)).comp (MulAut.conj β⁻¹).toMonoidHom
def prodLev {n : ℕ} (β : GL (Fin n) (Lev.EAf D)) (P : Finset (Pl D.host.E)) {n' : P → ℕ} (h : ∀ w, n' w = n)
    (K : ∀ w : P, Subgroup (GL (Fin (n' w)) (Kw w.1))) : Subgroup (GL (Fin n) (Lev.EAf D)) :=
  (⨅ w : P, (K w).comap (inBasis (h w) β w)) ⊓
    ⨅ (w' : Pl D.host.E) (_ : ∀ w ∈ P, w'.under (𝓞 D.host.F) ≠ w.under (𝓞 D.host.F)), (KO (Kw w') _).comap (inBasis rfl β w')
theorem exists_finEmb {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε) (y : GfC A) :
    ∃ x : GfC B, EmbRel B A d.ι x.1 y.1 := by
  obtain ⟨g, hg, -⟩ := GlobalTheory.AutFunCounterexample.embRel_existsUnique B A d.ι d.isom y.1
  refine ⟨⟨g, Units.ext ?_⟩, hg⟩
  let π := (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E)).toRingHom
  have hy : (matHom A y.1).1.map π = 1 := congrArg Units.val y.2
  set P := frameMat B A d.ι
  set C := Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * B.gram
  have hG : C * P = A.gram := GlobalTheory.AutFunCounterexample.gram_pull B A d.ι d.isom
  set N : Matrix (Fin B.rank) (Fin B.rank) D.host.E := 1 - P * (A.gram⁻¹ * C) with hN
  have hC : C * N = 0 := by
    rw [hN, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (GlobalTheory.AutFunCounterexample.gram_det_ne A).isUnit, Matrix.one_mul, sub_self]
  have h1 : (matHom B g).1 * N.map (incA D) = N.map (incA D) := by
    ext i j
    exact congr_fun (hg.2 (fun k => N k j) (by funext k; exact congr_fun (congr_fun hC k) j)) i
  refine GlobalTheory.AutFunCounterexample.split_gen (π.comp (incA D)) P (A.gram⁻¹ * C) ((matHom B g).1.map π) 1 ?_ ?_
  · have := congrArg (·.map π) h1
    simp only [Matrix.map_mul] at this
    exact this.trans (Matrix.one_mul _).symm
  · have := congrArg (·.map π) hg.1
    simp only [Matrix.map_mul, hy, Matrix.mul_one] at this
    exact this.trans (Matrix.one_mul _).symm
def finEmb {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε) (y : GfC A) : GfC B := (exists_finEmb d y).choose
def IsSumFrame {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε) (w : Pl D.host.E) (β : GL (Fin A.rank) (Lev.EAf D))
    (β' : GL (Fin B.rank) (Lev.EAf D)) (u : Fin c → Kw w) : Prop :=
  (loc w β').val.submatrix id (frame d.rank) =
    fromCols ((frameMat B A d.ι).map (algebraMap D.host.E (Kw w)) * (loc w β).val)
      (d.a.map (algebraMap D.host.E (Kw w)) * diagonal u)
def frameSign (R : Type) [Ring R] (c : ℕ) (p : Fin c) : R := if c < 2 * p.1 + 1 then -1 else 1
example : frameSign ℤ 3 = ![1, 1, -1] ∧ frameSign ℤ 2 = ![1, -1] := by decide
section Wt
variable {ι : Type} [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
open Classical in

def funOf : VV ℂ σ →ₗ[ℂ] VV ℂ fun τ => (σ τ).dual :=
  if h : ∃ φ : VV ℂ σ →ₗ[ℂ] VV ℂ fun τ => (σ τ).dual, ∀ F, IsFunForm σ F (φ F) then h.choose else 0
open Classical in

def covOf : (VV ℂ fun τ => (σ τ).dual) →ₗ[ℂ] VV ℂ σ :=
  if h : ∃ φ : (VV ℂ fun τ => (σ τ).dual) →ₗ[ℂ] VV ℂ σ, ∀ f, IsFunForm σ (φ f) f then h.choose else 0
def ReadOK : Prop := (∀ F, IsFunForm σ F (funOf σ F)) ∧ ∀ f, IsFunForm σ (covOf σ f) f
def brPair {N : ℕ} (hN : N = n + 1) (Λ : ι → DomWeight N) : VV ℂ Λ →ₗ[ℂ] (VV ℂ fun τ => (σ τ).dual) →ₗ[ℂ] ℂ :=
  (pairBK σ).compl₁₂ (Formalism.L2.Col.Br.brStd hN Λ σ) (covOf σ)
end Wt
noncomputable def chainTo {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) :
    ∀ n, V 0 →ₗ[ℂ] V n
  | 0 => LinearMap.id
  | n + 1 => k n ∘ₗ chainTo k n
example {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (v : V 0) :
    chainTo k 2 v = k 1 (k 0 v) := rfl
theorem one_le_sLen : 1 ≤ sLen D := (odd_sLen D).pos
def unitVol (w : Pl D.host.E) : Measure (Kw w) := GlobalTheory.SplitWeil.Model.exists_isUnitVol.choose
def bareGrid (w : Pl D.host.E) : Grid (Kw w) := ⟨D.R.m, D.R.r, D.R.t, sLen D, 1, 1, 1⟩
def genAt (w : Pl D.host.E) (𝔞 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : (Kw w)ˣ :=
  unifAt w ^ FractionalIdeal.count D.host.E w 𝔞
def aaElt (w : Pl D.host.E) (j : ℕ) : GL (Fin ((bareGrid w).rank ((bareGrid w).m, j))) (Kw w) :=
  SplitFlip.diagGL fun a => if topRank (bareGrid w) j ≤ a then genAt w D.host.AA ^ (D.R.m - 1 - j - (a - topRank (bareGrid w) j)) *
    (genAt w D.host.AAbar ^ (a - topRank (bareGrid w) j + 1))⁻¹ else 1
def aaVac (w : Pl D.host.E) : (bareGrid w).Args → ℂ :=
  Set.indicator {z | ∀ b ∈ oppositePath (bareGrid w).m, ∀ i j, ((genAt w D.host.AA)⁻¹ : (Kw w)ˣ) * z b i j ∈ 𝒪[Kw w]} 1
variable {G : GridData L sc} (W : G.Weil)
def aaTerm (w : Pl D.host.E) : UnfTerm (bareGrid w) :=
  unfTerm (psiAt W w) (unitVol w) false (Reps.through (G := bareGrid w) one_le_sLen (fun _ => KO _ _) (aaElt w)) (aaVac w)
    fun i => DoubleCoset.mk _ _ (aaElt w (i + 1))
def aaScalar (w : Pl D.host.E) : ℂ :=
  (aaTerm W w).coef * (aaTerm W w).datum 0 0 * ((oppositePath D.R.m).map fun b =>
    apow (genAt w D.host.AAbar / genAt w D.host.AA) (((bareGrid w).rank b.src * (bareGrid w).rank b.tgt : ℕ) / 4)).prod
variable (G) in

theorem topRank_eq (t : T) (w : Pl D.host.E) {j : ℕ} (h : j ≤ D.R.m) : topRank (locGrid G t w) j = (G.V (.top j)).rank :=
  (G.isV (X := .top j) h fun _ e => by cases e).rank.symm
structure GridChoice (U : Set T) where

  B : Frames G

  βp : ∀ j, GL (Fin (G.V (.top j)).rank) (Lev.EAf D)

  βp_is : ∀ j, j ≤ D.R.m → IsFrame (βp j) (G.Λ (.top j))

  row : ∀ t ∈ U, ∀ w ∈ locPl G t, ∀ j (hj : j < D.R.m), IsSumFrame (G.rowDec j hj) w (βp j) (B.β D.R.m j) fun p =>
    frameSign _ _ p * (unifAt w : Kw w) ^ if j = 0 then cosExp G w * (p.1 + 1) else 0

  last : ∀ t ∈ U, ∀ w ∈ locPl G t, IsSumFrame G.sp.topDec w (B.β D.R.m D.R.m) (βp D.R.m) 1

  N : Std G U

  Z : Normal W N

  PA : Finset (Pl D.host.E)

  PA_dvd : ∀ w ∈ PA, FractionalIdeal.count D.host.E w D.host.AA ≠ 0 ∨ FractionalIdeal.count D.host.E w D.host.AAbar ≠ 0

  PA_one : ∀ w, FractionalIdeal.count D.host.E w D.host.AA ≠ 0 →
    ∃! w', w' ∈ PA ∧ w'.under (𝓞 D.host.F) = w.under (𝓞 D.host.F)
variable (G) in

abbrev PureDat (t : T) : Type := (∀ j : Fin D.R.m, FinDatum G t (.top t j)) × ∀ i : Fin D.R.m, FinDatum G t (.chi i D.R.m)
variable (G) in

abbrev CosFam (t : T) : Type := ∀ w : locPl G t, Cosets (G := locGrid G t w) one_le_sLen (givenLevel G t w)
variable (G) in
open Classical in

def keepAt (w : Pl D.host.E) : Bool := decide (w ∉ G.pl.W0)
variable (G) in

def repsAt (t : T) (w : Pl D.host.E) : Reps (G := locGrid G t w) one_le_sLen (givenLevel G t w) :=
  Reps.through _ _ (stair _ (unifAt w) (cosExp G w))
namespace GridChoice
variable {W} {U : Set T} (S : GridChoice W U) (t : T) (Φ : G.Datum)
def sAA : ℂ := ∏ w ∈ S.PA, aaScalar W w
def term (β : CosFam G t) (w : locPl G t) : UnfTerm (locGrid G t w) :=
  unfTerm (psiAt W w.1) (unitVol w.1) (keepAt G w) (repsAt G t w) (Tflip W S.B t Φ w) (β w)
def supp : Set (CosFam G t) :=
  {β | ∀ w : locPl G t, β w ∈ unfSupport (psiAt W w.1) (unitVol w.1) (keepAt G w) (repsAt G t w) (Tflip W S.B t Φ w)}
def colAt (w : Pl D.host.E) (x : ∀ j : Fin D.R.m, WO (G.V (.top j)) (G.V (.top (j + 1)))) : ColArgs (locGrid G t w) := fun j =>
  if h : j < D.R.m then (((loc w (S.βp (j + 1)))⁻¹).val * Matrix.map (x ⟨j, h⟩) ((cpt w).comp (toEAf D)) *
    (loc w (S.βp j)).val).submatrix (Fin.cast (topRank_eq G t w h)) (Fin.cast (topRank_eq G t w h.le)) else 0
def rowAt (w : Pl D.host.E) (y : ∀ i : Fin D.R.m, WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T))) :
    RowArgs (locGrid G t w) := fun i =>
  if h : i < D.R.m then (S.B.coord t w (X := (i, D.R.m)) (Y := (i + 1, D.R.m)) ⟨h.le, le_rfl⟩ ⟨h, le_rfl⟩
    (Matrix.map (y ⟨i, h⟩) ((cpt w).comp (toEAf D))))ᵀ else 0
def IsExpansion (β : CosFam G t) (τ : PureDat G t →₀ ℂ) : Prop :=
  ∃ e : AE D, IsIdemSum e (locPl G t) ∧
    (∀ d ∈ τ.support, (∀ j, (d.1 j).P = locPl G t ∧ (d.1 j).e = e ∧ (d.1 j).z = 1) ∧
      ∀ i, (d.2 i).P = locPl G t ∧ (d.2 i).e = e ∧ (d.2 i).z = 1) ∧
    ∀ (x : ∀ j : Fin D.R.m, WO (G.V (.top j)) (G.V (.top (j + 1))))
      (y : ∀ i : Fin D.R.m, WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T))), (∀ j, IsHalf e (x j)) → (∀ i, IsHalf e (y i)) →
      (τ.sum fun d c => c * (∏ j, (d.1 j).fn (x j)) * ∏ i, (d.2 i).fn (y i)) =
        ∏ w, (S.term t Φ β w).datum (S.colAt t w x) (S.rowAt t w y)
def levTop (β : CosFam G t) : ∀ j, j < D.R.m → Subgroup (GL (Fin (G.V (.top j)).rank) (Lev.EAf D))
  | 0, _ => G.Kplus
  | j + 1, h => prodLev (S.βp (j + 1)) (locPl G t) (fun w => topRank_eq G t w h.le) fun w => (S.term t Φ β w).pr _ j.succ_pos h
def levRow (i : ℕ) (h : i ≤ D.R.m) : Subgroup (GL (Fin (G.V (.grid i D.R.m)).rank) (Lev.EAf D)) :=
  prodLev (S.B.β i D.R.m) (locPl G t) (fun w => rank_vertex G t w (X := (i, D.R.m)) ⟨h, le_rfl⟩)
    fun w => givenLevel G t w (i, D.R.m)
abbrev Classes (β : CosFam G t) : Type :=
  (∀ j : Fin D.R.m, FinCl _ (S.levTop t Φ β j j.2)) × ∀ i : Fin (D.R.m + 1), FinCl _ (S.levRow t i (Nat.le_of_lt_succ i.2))
variable {t Φ} {β : CosFam G t}
def ptRow (c : S.Classes t Φ β) (i : ℕ) : FinPt G (.grid i D.R.m) := if h : i < D.R.m + 1 then (c.2 ⟨i, h⟩).out else 1
def ptTop (c : S.Classes t Φ β) : ∀ j, FinPt G (.top j) :=
  Function.update (fun j => if h : j < D.R.m then (c.1 ⟨j, h⟩).out else 1) D.R.m (finEmb G.sp.topDec (S.ptRow c D.R.m))
def invGam (c : S.Classes t Φ β) : ℂ :=
  (∏ j : Fin D.R.m, (gamOrd _ (S.levTop t Φ β j j.2) (c.1 j).out : ℂ)⁻¹) *
    ∏ i : Fin (D.R.m + 1), (gamOrd _ (S.levRow t i (Nat.le_of_lt_succ i.2)) (c.2 i).out : ℂ)⁻¹
def colMap (d : PureDat G t) (x : ∀ j, FinPt G (.top j)) : VV ℂ (wt G (.top 0)) →ₗ[ℂ] VV ℂ (wt G (.top D.R.m)) :=
  chainTo (V := fun j => VV ℂ (wt G (.top j)))
    (fun j => if h : j < D.R.m then S.Z.kkMap 1 (d.1 ⟨j, h⟩) (x j) (x (j + 1)) else 0) D.R.m ∘ₗ
    rhoVr (tauE D) _ (S.N.fr (.top 0))⁻¹
def rowMap (d : PureDat G t) (y : ∀ i, FinPt G (.grid i D.R.m)) :
    VV ℂ (listedWt G (.grid 0 D.R.m)) →ₗ[ℂ] VV ℂ (wt G (.grid D.R.m D.R.m)) :=
  chainTo (V := fun i => VV ℂ (wt G (.grid i D.R.m)))
    (fun i => if h : i < D.R.m then S.Z.kkMap 1 (d.2 ⟨i, h⟩) (y i) (y (i + 1)) else 0) D.R.m ∘ₗ
    rhoVr (tauE D) _ (S.N.fr (.grid 0 D.R.m))⁻¹ ∘ₗ funOf (listedWt G (.grid 0 D.R.m))
def pairAt (τ : PureDat G t →₀ ℂ) (c : S.Classes t Φ β) :
    VV ℂ (wt G (.top 0)) →ₗ[ℂ] VV ℂ (listedWt G (.grid 0 D.R.m)) →ₗ[ℂ] ℂ :=
  τ.sum fun d a => a • (brPair (listedWt G (.grid D.R.m D.R.m)) G.sp.topDec.rank.symm (wt G (.top D.R.m))).compl₁₂
    (S.colMap d (S.ptTop c)) (S.rowMap d (S.ptRow c))
def classSum (Φ : G.Datum) (β : CosFam G t) (τ : PureDat G t →₀ ℂ) (Ψ : FinPt G (.top 0) → VV ℂ (wt G (.top 0)))
    (F : FinPt G (.grid 0 D.R.m) → VV ℂ (listedWt G (.grid 0 D.R.m))) : ℂ :=
  ∑ᶠ c : S.Classes t Φ β, S.invGam c * S.pairAt τ c (Ψ (S.ptTop c 0)) (F (S.ptRow c 0))
variable (t Φ)
def vCore (Ψ : FinPt G (.top 0) → VV ℂ (wt G (.top 0))) (F : FinPt G (.grid 0 D.R.m) → VV ℂ (listedWt G (.grid 0 D.R.m))) : ℂ :=
  ∑ᶠ β ∈ S.supp t Φ, (∏ w, ((S.term t Φ β w).coef : ℂ)) * S.classSum Φ β (Classical.epsilon (S.IsExpansion t Φ β)) Ψ F
structure SumOK : Prop where

  flat : ∀ w ∈ locPl G t, FlatIntegrable (G := locGrid G t w) one_le_sLen (psiAt W w) (unitVol w) (Tflip W S.B t Φ w)

  flatA : ∀ w ∈ S.PA, FlatIntegrable (G := bareGrid w) one_le_sLen (psiAt W w) (unitVol w) (aaVac w)

  fin : (S.supp t Φ).Finite

  ex : ∀ β ∈ S.supp t Φ, ∃ τ, S.IsExpansion t Φ β τ

  vec : ∀ β τ, S.IsExpansion t Φ β τ → ∀ d ∈ τ.support, (∀ j, S.Z.HasVec (d.1 j)) ∧ ∀ i, S.Z.HasVec (d.2 i)

  indep : ∀ β τ τ', S.IsExpansion t Φ β τ → S.IsExpansion t Φ β τ' → ∀ c : S.Classes t Φ β, S.pairAt τ c = S.pairAt τ' c

  cls : ∀ β, Finite (S.Classes t Φ β)

  gam : ∀ β (c : S.Classes t Φ β), S.invGam c ≠ 0

  wts : ∀ i, i < D.R.m → WtOK G (.top t i) ∧ WtOK G (.chi i D.R.m)

  br : ∀ τ, Formalism.L2.Col.Br.Interlace G.sp.topDec.rank.symm (wt G (.top D.R.m) τ) (listedWt G (.grid D.R.m D.R.m) τ) ∧
    Formalism.L2.Col.Br.SameShift (wt G (.top D.R.m) τ) (listedWt G (.grid D.R.m D.R.m) τ)

  read : ReadOK (listedWt G (.grid 0 D.R.m)) ∧ ReadOK (listedWt G (.grid D.R.m D.R.m))
variable {S t Φ}
end GridChoice
variable (G) in

theorem wt_top_eq : wt G (.top 0) = LaP G := funext fun τ => by
  have h : (wt G (.top 0) τ).w = (LaP G τ).w := funext (wt_top_zero G (rank_Xp G) τ)
  generalize wt G (.top 0) τ = a at h
  generalize LaP G τ = b at h
  cases a; cases b; cases h; rfl
def psiC (Ψ : GLf G → WtSp G) (x : FinPt G (.top 0)) : VV ℂ (wt G (.top 0)) :=
  ⟨(GlobalTheory.CoefModel.mapVV D.what₂.embLL (LaP G) (Ψ (finG (Xp G) x))).1, by rw [wt_top_eq]; exact Subtype.prop _⟩
variable (G) in

theorem rank_zero_m : D.sp.X'.rank = (G.V (.grid 0 D.R.m)).rank := (congrArg (·.sp.rank) (colY_m L)).symm
def toXf (y : FinPt G (.grid 0 D.R.m)) : Bridge.Gf D.sp.X' :=
  (finHom D.sp.X').rangeRestrict (cast (congrArg (fun X : LSp D => GA D X.sp) (colY_m L)) y.1)
end GlobalTheory.FunObj
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : Consts}
  {G : GridData R.toLevCh sc} (W : G.Weil)
structure SumChoice (U : Set T) extends GridChoice W U where

  co : R.cX.W →ₗ[ℂ] VV ℂ (listedWt G (.grid 0 D.R.m))

  co_is : ∃ gram c₀ c₁, Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gram c₀ c₁ ∧
    ∀ v, (co (c₀ v)).1 = MvPolynomial.rename (Prod.map id (Prod.map (Fin.cast (rank_zero_m G)) (Fin.cast (rank_zero_m G))))
      (MvPolynomial.map D.what₂.embLL v.1)
variable {U : Set T} (S : SumChoice W U)
variable {W} in

def SumChoice.formC (t : T) (u : (R.HX t).H) (y : FinPt G (.grid 0 D.R.m)) : VV ℂ (listedWt G (.grid 0 D.R.m)) :=
  S.co ((R.HX t).e u (toXf y))
def vPair (t : T) (u : (R.HX t).H) (Ψ : GLf G → WtSp G) (Φ : G.Datum) : ℂ :=
  S.sAA * S.vCore t Φ (psiC Ψ) (S.formC t u)
def vSum (rp : ClassReps G) {n : ℕ} (e : Fin n ≃ TestIx G × VVIdx (LaP G)) (t : T) (F : A.fam.amb.FR t) (a : Fin n) : ℂ :=
  vPair W S t (R.jX t F) (psi rp e a) (datumOf e a)
variable (rp : ClassReps G) {n : ℕ} (e : Fin n ≃ TestIx G × VVIdx (LaP G)) (t : T)
end GlobalTheory.FunObj
end


