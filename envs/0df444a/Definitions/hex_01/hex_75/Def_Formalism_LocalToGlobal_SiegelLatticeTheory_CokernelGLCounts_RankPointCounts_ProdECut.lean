-- Prove2me | Definitions.hex_01.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdECut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdECut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:53:00.593842+00:00
-- url     : https://prove2.me/theorems/01752baa-0402-53aa-b64f-cbe08ab6cc60
-- title:
--   Prod ECut
-- statement:
--   Definitions and structural lemmas for Prod ECut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdECut.lean

import Mathlib
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_bf.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEGen
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_a7.hex_4b.Thm_Formalism_L2_SG_Pf_PCount_intLow_mul
import Theorems.hex_25.hex_50.Thm_Formalism_L2_SG_Pf_PCount_intLow_one
import Theorems.hex_6d.hex_9d.Thm_Formalism_L2_SG_Pf_PCount_intUp_mul
import Theorems.hex_57.hex_c7.Thm_Formalism_L2_SG_Pf_PCount_intUp_one
import Theorems.hex_9f.hex_b4.Thm_Formalism_L2_SG_Pf_StabShape_lOf_diag
import Theorems.hex_f9.hex_37.Thm_Formalism_L2_SG_Pf_StabShape_lOf_mul
import Theorems.hex_b9.hex_3f.Thm_Formalism_L2_SG_Pf_StabShape_lOf_one
import Theorems.hex_0e.hex_81.Thm_Formalism_L2_SG_Pf_StabShape_move
import Theorems.hex_0c.hex_62.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_ptMat_isUnit
import Theorems.hex_64.hex_80.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_inv
import Theorems.hex_58.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_lvk_f
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_Pf_UnipB_lvk_inl
import Theorems.hex_33.hex_aa.Thm_Formalism_L2_SG_Pf_UnipB_lvk_w
import Theorems.hex_b1.hex_39.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intLow_inv
import Theorems.hex_83.hex_28.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intLow_mul
import Theorems.hex_3b.hex_d8.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intLow_one
import Theorems.hex_88.hex_81.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intUp_inv
import Theorems.hex_26.hex_3e.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intUp_mul
import Theorems.hex_e5.hex_bf.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intUp_one
import Theorems.hex_da.hex_bc.Thm_Formalism_L2_SG_Pf_ZsVolGrp_zhatOM_zhatOM
import Theorems.hex_d4.hex_9b.Thm_Formalism_L2_SG_Pf_isLoUni_mul
import Theorems.hex_e5.hex_4b.Thm_Formalism_L2_SG_Pf_isUpUni_mul
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_LowerIntegralMul_intLow_mul
import Theorems.hex_a1.hex_e6.Thm_GlobalTheory_UpperUnipotentMul_isUpUni_mul
import Theorems.hex_a1.hex_a5.Thm_GlobalTheory_UpperUnipotentProductInertiaEigenvalues_isUpUni_mul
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d
import Theorems.hex_3f.hex_0a.Thm_P2M_Formalism_L2_SG_Pf_StabShape__Of_diag_6d0ef6a86407
import Theorems.hex_24.hex_af.Thm_P2M_Formalism_L2_SG_Pf_StabShape__Of_mul_f1f41a134886
import Theorems.hex_23.hex_fc.Thm_P2M_Formalism_L2_SG_Pf_StabShape__Of_one_678e82598d8e
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_02.hex_f7.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_MG_val_mul
import Theorems.hex_bb.hex_19.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isLoUni_mul
import Theorems.hex_53.hex_0f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isUpUni_mul
import Theorems.hex_fd.hex_bf.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_move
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_f
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_inl
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_w
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
attribute [local simp] PI.NRL.coe_cj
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape
namespace Formalism.L2.SG.Pf.ProdE
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
abbrev MP (p : PlF D) : Type := Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep
abbrev GLp (p : PlF D) : Type := Matrix.GeneralLinearGroup (Fin (D.R.rS + 1)) (D.s.atP p).Ep
def Y0 (p : PlF D) : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep :=
  Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (ZhatOM (ptMat w))
def StP (p : PlF D) : Subgroup (GLp p × (GLp p)ᵐᵒᵖ) where
  carrier := {x | IsLoUni (x.1 : MP p) ∧ IsUpUni ((x.2.unop : GLp p) : MP p) ∧
    (x.1 : MP p) * Y0 M δ u u' w p * ((x.2.unop : GLp p) : MP p) = Y0 M δ u u' w p}
  one_mem' := ⟨ZsVolGrp.isLoUni_one, ZsVolGrp.isUpUni_one, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, ?_⟩
    · show IsLoUni ((x.1 * y.1 : GLp p) : MP p)
      rw [Units.val_mul]; exact ZsVolGrp.isLoUni_mul hx1 hy1
    · show IsUpUni (((x.2 * y.2).unop : GLp p) : MP p)
      rw [MulOpposite.unop_mul, Units.val_mul]; exact ZsVolGrp.isUpUni_mul hy2 hx2
    · show ((x.1 * y.1 : GLp p) : MP p) * _ * (((x.2 * y.2).unop : GLp p) : MP p) = _
      rw [MulOpposite.unop_mul, Units.val_mul, Units.val_mul]
      calc (x.1 : MP p) * (y.1 : MP p) * Y0 M δ u u' w p *
            (((y.2.unop : GLp p) : MP p) * ((x.2.unop : GLp p) : MP p))
          = (x.1 : MP p) * ((y.1 : MP p) * Y0 M δ u u' w p * ((y.2.unop : GLp p) : MP p)) *
              ((x.2.unop : GLp p) : MP p) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hy3, hx3]
  inv_mem' := by
    rintro x ⟨hx1, hx2, hx3⟩
    refine ⟨?_, ?_, ?_⟩
    · show IsLoUni ((x.1⁻¹ : GLp p) : MP p)
      rw [Matrix.coe_units_inv]; exact (ZsVolGrp.isLoUni_inv hx1).1
    · show IsUpUni (((x.2⁻¹).unop : GLp p) : MP p)
      rw [MulOpposite.unop_inv, Matrix.coe_units_inv]; exact (ZsVolGrp.isUpUni_inv hx2).1
    · show ((x.1⁻¹ : GLp p) : MP p) * _ * (((x.2⁻¹).unop : GLp p) : MP p) = _
      rw [MulOpposite.unop_inv]
      have h1 : ((x.1⁻¹ : GLp p) : MP p) * (x.1 : MP p) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 : ((x.2.unop : GLp p) : MP p) * (((x.2.unop)⁻¹ : GLp p) : MP p) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      conv_lhs => rw [← hx3]
      calc ((x.1⁻¹ : GLp p) : MP p) * ((x.1 : MP p) * Y0 M δ u u' w p * ((x.2.unop : GLp p) : MP p)) *
            (((x.2.unop)⁻¹ : GLp p) : MP p)
          = (((x.1⁻¹ : GLp p) : MP p) * (x.1 : MP p)) * Y0 M δ u u' w p *
              (((x.2.unop : GLp p) : MP p) * (((x.2.unop)⁻¹ : GLp p) : MP p)) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
def AP (p : PlF D) : Subgroup (StP M δ u u' w p) where
  carrier := {x | Formalism.MainNotions.S.TieN.IntLow (M p) ((x.1.1 : GLp p) : MP p) ∧
    Formalism.MainNotions.S.TieN.IntUp (M p) ((x.1.2.unop : GLp p) : MP p)}
  one_mem' := ⟨ZsVolGrp.intLow_one _, ZsVolGrp.intUp_one _⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · show Formalism.MainNotions.S.TieN.IntLow (M p) (((x.1.1 * y.1.1 : GLp p)) : MP p)
      rw [Units.val_mul]; exact ZsVolGrp.intLow_mul _ hx1 hy1
    · show Formalism.MainNotions.S.TieN.IntUp (M p) (((x.1.2 * y.1.2).unop : GLp p) : MP p)
      rw [MulOpposite.unop_mul, Units.val_mul]; exact ZsVolGrp.intUp_mul _ hy2 hx2
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · show Formalism.MainNotions.S.TieN.IntLow (M p) (((x.1.1)⁻¹ : GLp p) : MP p)
      rw [Matrix.coe_units_inv]; exact (ZsVolGrp.intLow_inv _ hx1).1
    · show Formalism.MainNotions.S.TieN.IntUp (M p) ((((x.1.2)⁻¹).unop : GLp p) : MP p)
      rw [MulOpposite.unop_inv, Matrix.coe_units_inv]; exact (ZsVolGrp.intUp_inv _ hx2).1
def CP (p : PlF D) (Lp Lpi Up Upi : MP p) (hL : Lpi * Lp = 1) (hU : Up * Upi = 1) : Subgroup (StP M δ u u' w p) where
  carrier := {x | Formalism.MainNotions.S.TieN.IntLow (M p) (Lp * ((x.1.1 : GLp p) : MP p) * Lpi) ∧
    Formalism.MainNotions.S.TieN.IntUp (M p) (Upi * ((x.1.2.unop : GLp p) : MP p) * Up)}
  one_mem' := by
    refine ⟨?_, ?_⟩
    · show Formalism.MainNotions.S.TieN.IntLow (M p) (Lp * ((1 : GLp p) : MP p) * Lpi)
      rw [Units.val_one, Matrix.mul_one, show Lp * Lpi = 1 from (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hL]
      exact ZsVolGrp.intLow_one _
    · show Formalism.MainNotions.S.TieN.IntUp (M p) (Upi * ((1 : GLp p) : MP p) * Up)
      rw [Units.val_one, Matrix.mul_one, show Upi * Up = 1 from (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hU]
      exact ZsVolGrp.intUp_one _
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · show Formalism.MainNotions.S.TieN.IntLow (M p) (Lp * ((x.1.1 * y.1.1 : GLp p) : MP p) * Lpi)
      rw [Units.val_mul]
      have e : Lp * ((x.1.1 : GLp p) * (y.1.1 : GLp p) : MP p) * Lpi =
          (Lp * ((x.1.1 : GLp p) : MP p) * Lpi) * (Lp * ((y.1.1 : GLp p) : MP p) * Lpi) := by
        rw [show (Lp * ((x.1.1 : GLp p) : MP p) * Lpi) * (Lp * ((y.1.1 : GLp p) : MP p) * Lpi) =
          Lp * ((x.1.1 : GLp p) : MP p) * (Lpi * Lp) * ((y.1.1 : GLp p) : MP p) * Lpi by simp only [Matrix.mul_assoc],
          hL, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      rw [e]; exact ZsVolGrp.intLow_mul _ hx1 hy1
    · show Formalism.MainNotions.S.TieN.IntUp (M p) (Upi * (((x.1.2 * y.1.2).unop : GLp p) : MP p) * Up)
      rw [MulOpposite.unop_mul, Units.val_mul]
      have e : Upi * (((y.1.2.unop : GLp p) : MP p) * ((x.1.2.unop : GLp p) : MP p)) * Up =
          (Upi * ((y.1.2.unop : GLp p) : MP p) * Up) * (Upi * ((x.1.2.unop : GLp p) : MP p) * Up) := by
        rw [show (Upi * ((y.1.2.unop : GLp p) : MP p) * Up) * (Upi * ((x.1.2.unop : GLp p) : MP p) * Up) =
          Upi * ((y.1.2.unop : GLp p) : MP p) * (Up * Upi) * ((x.1.2.unop : GLp p) : MP p) * Up by
            simp only [Matrix.mul_assoc], hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      rw [e]; exact ZsVolGrp.intUp_mul _ hy2 hx2
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    have hLL : Lp * Lpi = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hL
    have hUU : Upi * Up = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hU
    refine ⟨?_, ?_⟩
    · show Formalism.MainNotions.S.TieN.IntLow (M p) (Lp * (((x.1.1)⁻¹ : GLp p) : MP p) * Lpi)
      have hinv := ZsVolGrp.intLow_inv _ hx1
      have e : Lp * (((x.1.1)⁻¹ : GLp p) : MP p) * Lpi = (Lp * ((x.1.1 : GLp p) : MP p) * Lpi)⁻¹ := by
        symm
        apply Matrix.inv_eq_left_inv
        rw [show Lp * (((x.1.1)⁻¹ : GLp p) : MP p) * Lpi * (Lp * ((x.1.1 : GLp p) : MP p) * Lpi) =
          Lp * ((((x.1.1)⁻¹ : GLp p) : MP p) * (Lpi * Lp) * ((x.1.1 : GLp p) : MP p)) * Lpi by
            simp only [Matrix.mul_assoc], hL, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.mul_one, hLL]
      rw [e]; exact hinv.1
    · show Formalism.MainNotions.S.TieN.IntUp (M p) (Upi * ((((x.1.2)⁻¹).unop : GLp p) : MP p) * Up)
      rw [MulOpposite.unop_inv]
      have hinv := ZsVolGrp.intUp_inv _ hx2
      have e : Upi * (((x.1.2.unop)⁻¹ : GLp p) : MP p) * Up = (Upi * ((x.1.2.unop : GLp p) : MP p) * Up)⁻¹ := by
        symm
        apply Matrix.inv_eq_left_inv
        rw [show Upi * (((x.1.2.unop)⁻¹ : GLp p) : MP p) * Up * (Upi * ((x.1.2.unop : GLp p) : MP p) * Up) =
          Upi * ((((x.1.2.unop)⁻¹ : GLp p) : MP p) * (Up * Upi) * ((x.1.2.unop : GLp p) : MP p)) * Up by
            simp only [Matrix.mul_assoc], hU, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.mul_one, hUU]
      rw [e]; exact hinv.1
section PiP
theorem lOf_low {p : PlF D} (a b : Formalism.L2.SG.PairVal.MatR D) (ha : IsLoUni a) (hb : IsUpUni b) (i j : Fin (D.R.rS + 1))
    (hij : i < j) : lOf δ M p a b i j = 0 := by
  cases h : (M p).split with
  | none => simp only [lOf, h, lL, Matrix.of_apply, (ha i j).1 hij, map_zero, mul_zero, zero_mul]
  | some g =>
    simp only [lOf, h, lG, Matrix.of_apply, (ha i j).1 hij, (hb j i).1 hij]
    simp
theorem ρOf_up {p : PlF D} (a b : Formalism.L2.SG.PairVal.MatR D) (ha : IsLoUni a) (hb : IsUpUni b) (i j : Fin (D.R.rS + 1))
    (hij : j < i) : ρOf δ M p a b i j = 0 := by
  cases h : (M p).split with
  | none => simp only [ρOf, h, ρL, Matrix.of_apply, (hb i j).1 hij]; simp
  | some g =>
    simp only [ρOf, h, ρG, Matrix.of_apply, (hb i j).1 hij, (ha j i).1 hij]
    simp
theorem lOf_loUni {p : PlF D} (hA : Agree δ M p) (a b : Formalism.L2.SG.PairVal.MatR D) (ha : IsLoUni a) (hb : IsUpUni b) :
    IsLoUni (lOf δ M p a b) := fun i j =>
  ⟨fun h => lOf_low M δ a b ha hb i j h, fun h => by subst h; exact lOf_diag δ M hA a b ha hb i⟩
theorem ρOf_upUni {p : PlF D} (hA : Agree δ M p) (a b : Formalism.L2.SG.PairVal.MatR D) (ha : IsLoUni a) (hb : IsUpUni b) :
    IsUpUni (ρOf δ M p a b) := fun i j =>
  ⟨fun h => ρOf_up M δ a b ha hb i j h, fun h => by subst h; exact ρOf_diag δ M hA a b ha hb i⟩
theorem bOf_spec (β : VolPinAsm.StG w) : IsLoUni ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) ∧
    IsUpUni (VolPinAsm.bOf w β) ∧
    ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * ptMat w * VolPinAsm.bOf w β = ptMat w := by
  obtain ⟨ha, b, hb, hW⟩ := β.2
  have hWu := Formalism.L2.SG.Pf.StabilizerIndexVolumes.ptMat_isUnit (K := D.host.E) w
  have e : VolPinAsm.bOf w β = b := by
    unfold VolPinAsm.bOf
    have h1 : ((((β : Formalism.L2.SG.PairVal.GLR D))⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) *
        ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (ptMat w)⁻¹ * ((((β : Formalism.L2.SG.PairVal.GLR D))⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * ptMat w
        = (ptMat w)⁻¹ * ((((β : Formalism.L2.SG.PairVal.GLR D))⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) *
            (((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * ptMat w * b) := by rw [hW]
      _ = (ptMat w)⁻¹ * (((((β : Formalism.L2.SG.PairVal.GLR D))⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) *
            ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D)) * ptMat w * b := by simp only [Matrix.mul_assoc]
      _ = b := by rw [h1, Matrix.mul_one, Matrix.nonsing_inv_mul _ hWu, Matrix.one_mul]
  rw [e]
  exact ⟨ha, hb, hW⟩
theorem bOf_mul (β β' : Formalism.L2.SG.PairVal.GLR D) :
    VolPinAsm.bOf w (β * β') = VolPinAsm.bOf w β' * VolPinAsm.bOf w β := by
  have hWu := Formalism.L2.SG.Pf.StabilizerIndexVolumes.ptMat_isUnit (K := D.host.E) w
  unfold VolPinAsm.bOf
  rw [mul_inv_rev, Units.val_mul]
  calc (ptMat w)⁻¹ * (((β'⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) *
        ((β⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D)) * ptMat w
      = (ptMat w)⁻¹ * ((β'⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * (ptMat w * (ptMat w)⁻¹) *
          ((β⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * ptMat w := by
        rw [Matrix.mul_nonsing_inv _ hWu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
theorem bOf_one : VolPinAsm.bOf w (1 : Formalism.L2.SG.PairVal.GLR D) = 1 := by
  have hWu := Formalism.L2.SG.Pf.StabilizerIndexVolumes.ptMat_isUnit (K := D.host.E) w
  unfold VolPinAsm.bOf
  rw [inv_one, Units.val_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ hWu]
variable {p : PlF D} (hA : Agree δ M p)
def lU (β : Formalism.L2.SG.PairVal.GLR D) : GLp p :=
  ⟨lOf δ M p β (VolPinAsm.bOf w β), lOf δ M p (β⁻¹ : Formalism.L2.SG.PairVal.GLR D) (VolPinAsm.bOf w β⁻¹),
    by rw [← lOf_mul δ M hA, ← Units.val_mul, ← bOf_mul]
       simp only [mul_inv_cancel, inv_mul_cancel, Units.val_one, bOf_one]; exact lOf_one δ M hA,
    by rw [← lOf_mul δ M hA, ← Units.val_mul, ← bOf_mul]
       simp only [mul_inv_cancel, inv_mul_cancel, Units.val_one, bOf_one]; exact lOf_one δ M hA⟩
def ρU (β : Formalism.L2.SG.PairVal.GLR D) : GLp p :=
  ⟨ρOf δ M p β (VolPinAsm.bOf w β), ρOf δ M p (β⁻¹ : Formalism.L2.SG.PairVal.GLR D) (VolPinAsm.bOf w β⁻¹),
    by rw [← ρOf_mul δ M hA, ← Units.val_mul, ← bOf_mul]
       simp only [mul_inv_cancel, inv_mul_cancel, Units.val_one, bOf_one]; exact ρOf_one δ M hA,
    by rw [← ρOf_mul δ M hA, ← Units.val_mul, ← bOf_mul]
       simp only [mul_inv_cancel, inv_mul_cancel, Units.val_one, bOf_one]; exact ρOf_one δ M hA⟩
def πP : VolPinAsm.StG w →* StP M δ u u' w p where
  toFun β := ⟨(lU M δ w hA β, MulOpposite.op (ρU M δ w hA β)), by
    obtain ⟨ha, hb, hW⟩ := bOf_spec w β
    refine ⟨lOf_loUni M δ hA _ _ ha hb, ρOf_upUni M δ hA _ _ ha hb, ?_⟩
    show lOf δ M p ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) (VolPinAsm.bOf w β) * Y0 M δ u u' w p *
      ρOf δ M p ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) (VolPinAsm.bOf w β) = Y0 M δ u u' w p
    unfold Y0
    rw [← move δ M u u' hA _ _ ha hb, ZsVolGrp.zhatOM_zhatOM, hW]⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      show lOf δ M p ((1 : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D) (VolPinAsm.bOf w ((1 : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D)) = 1
      rw [OneMemClass.coe_one, bOf_one, Units.val_one, lOf_one δ M hA]
    · apply MulOpposite.unop_injective
      apply Units.ext
      show ρOf δ M p ((1 : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D) (VolPinAsm.bOf w ((1 : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D)) = 1
      rw [OneMemClass.coe_one, bOf_one, Units.val_one, ρOf_one δ M hA]
  map_mul' β β' := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      show lOf δ M p ((β * β' : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D) (VolPinAsm.bOf w ((β * β' : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D)) =
        lOf δ M p ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) (VolPinAsm.bOf w β) *
          lOf δ M p ((β' : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) (VolPinAsm.bOf w β')
      rw [Subgroup.coe_mul, bOf_mul, Units.val_mul, lOf_mul δ M hA]
    · apply MulOpposite.unop_injective
      apply Units.ext
      show ρOf δ M p ((β * β' : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D) (VolPinAsm.bOf w ((β * β' : VolPinAsm.StG w) : Formalism.L2.SG.PairVal.GLR D)) =
        ρOf δ M p ((β' : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) (VolPinAsm.bOf w β') *
          ρOf δ M p ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) (VolPinAsm.bOf w β)
      rw [Subgroup.coe_mul, bOf_mul, Units.val_mul, ρOf_mul δ M hA]
end PiP
section Props
open Formalism.L2.SG.Pf.ZsVolCut
variable {p : PlF D}
theorem lp_inv (hA : Agree δ M p) (L U : Formalism.L2.SG.PairVal.MatR D) (hL : IsLoUni L) (hU : IsUpUni U) :
    lOf δ M p L⁻¹ U⁻¹ * lOf δ M p L U = 1 := by
  rw [← lOf_mul δ M hA, (ZsVolGrp.isLoUni_inv hL).2.1, (ZsVolGrp.isUpUni_inv hU).2.2, lOf_one δ M hA]
theorem up_inv (hA : Agree δ M p) (L U : Formalism.L2.SG.PairVal.MatR D) (hL : IsLoUni L) (hU : IsUpUni U) :
    ρOf δ M p L U * ρOf δ M p L⁻¹ U⁻¹ = 1 := by
  rw [← ρOf_mul δ M hA, (ZsVolGrp.isLoUni_inv hL).2.1, (ZsVolGrp.isUpUni_inv hU).2.2, ρOf_one δ M hA]
def CPL (hA : Agree δ M p) (L U : Formalism.L2.SG.PairVal.MatR D) (hL : IsLoUni L) (hU : IsUpUni U) : Subgroup (StP M δ u u' w p) :=
  CP M δ u u' w p (lOf δ M p L U) (lOf δ M p L⁻¹ U⁻¹) (ρOf δ M p L U) (ρOf δ M p L⁻¹ U⁻¹)
    (lp_inv M δ hA L U hL hU) (up_inv M δ hA L U hL hU)
variable (F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
def ApproxC : Prop :=
  ∀ (γ : Formalism.L2.SG.TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1))
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : Formalism.L2.SG.PairVal.MatR D)
    (hE : HypE M δ u u' F0 what₂ γ w F' L U),
    ∃ S : Finset (PlF D),
      (∀ p ∉ S, AP M δ u u' w p = CPL M δ u u' w (hE.1 p) L U hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.1) ∧
      (∀ p, (CPL M δ u u' w (hE.1 p) L U hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.1).relIndex (AP M δ u u' w p) ≠ 0 ∧
        (AP M δ u u' w p).relIndex (CPL M δ u u' w (hE.1 p) L U hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.1) ≠ 0) ∧
      ∀ h : ∀ p, StP M δ u u' w p, ∃ g : VolPinAsm.StG w,
        (∀ p ∈ S, (h p)⁻¹ * πP M δ u u' w (hE.1 p) g ∈
          AP M δ u u' w p ⊓ CPL M δ u u' w (hE.1 p) L U hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.1) ∧
        ∀ p ∉ S, πP M δ u u' w (hE.1 p) g ∈ AP M δ u u' w p
def LocIdxC : Prop :=
  ∀ (γ : Formalism.L2.SG.TermDef.Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1))
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : Formalism.L2.SG.PairVal.MatR D)
    (hE : HypE M δ u u' F0 what₂ γ w F' L U) (p : PlF D),
    Formalism.L2.SG.Pf.IndexCocycleOrbits.IdxRatio (AP M δ u u' w p) (CPL M δ u u' w (hE.1 p) L U hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.1) =
      Formalism.L2.SG.LsDatumB.wtL M δ (D.mem u).A.T (D.mem u').A.T p w
        (Formalism.L2.SG.CntLocal.ZZP (M := M) δ u u' p (ZhatL (lf D F0) F') * Formalism.L2.SG.LsDatumB.sgnP p)
end Props
end Formalism.L2.SG.Pf.ProdE


