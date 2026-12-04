-- Prove2me | Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T18:25:44.21965+00:00
-- url     : https://prove2.me/theorems/c996eb09-00ec-54f6-b356-a603e22f4735
-- title:
--   All Rows PCount
-- statement:
--   Definitions and structural lemmas for All Rows PCount, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Theorems.hex_f5.hex_47.Thm_Formalism_DoubleCosetMeasures_P_GLRed_red_surj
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
import Theorems.hex_8d.hex_5c.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_iv_mem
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
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_99.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsAdd_hS_X
import Theorems.hex_f1.hex_f4.Thm_Formalism_L2_SG_Pf_AllRowsFin_rho_sec
import Theorems.hex_8f.hex_b9.Thm_Formalism_L2_SG_Pf_AllRowsKpp_jPred_one
import Theorems.hex_02.hex_89.Thm_Formalism_L2_SG_Pf_AllRowsRedKer_redKerP_holds
import Theorems.hex_fd.hex_d9.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_goodAt_rhoX
import Theorems.hex_aa.hex_5c.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_redMatB_one_of
import Theorems.hex_32.hex_4b.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_rhoX_apply
import Theorems.hex_8d.hex_dd.Thm_Formalism_L2_SG_Pf_AllRowsRho_rhoB_val
import Theorems.hex_5f.hex_c7.Thm_Formalism_L2_SG_Pf_AllRowsWt_PJ_inv
import Theorems.hex_31.hex_60.Thm_Formalism_L2_SG_Pf_KppIdx_wI_val
import Theorems.hex_92.hex_ae.Thm_Formalism_L2_SG_Pf_KppIdx_xI_val
import Theorems.hex_e1.hex_2e.Thm_Formalism_L2_SG_Pf_KppIdx_yI_val
import Theorems.hex_41.hex_da.Thm_Formalism_L2_SG_Pf_KppIdx_zI_val
import Theorems.hex_c8.hex_19.Thm_Formalism_L2_SG_Pf_KppLoc_rv_val
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_58.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_lvk_f
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_Pf_UnipB_lvk_inl
import Theorems.hex_33.hex_aa.Thm_Formalism_L2_SG_Pf_UnipB_lvk_w
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_BridgeCPX_cj_mul
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d
import Theorems.hex_b1.hex_de.Thm_PIW_AdelClassFin_DictGen_iv_mem
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_e6.hex_46.Thm_PI_ScPiBuildW_Rv_locFrame_e
import Theorems.hex_1a.hex_0b.Thm_PI_ScPiBuildW_Rv_locFrame_f
import Theorems.hex_ce.hex_54.Thm_PI_ScPiBuildW_Rv_locFrame_w
import Theorems.hex_62.hex_93.Thm_PI_ScPiBuildW_Rv_locFrame_z
import Theorems.hex_96.hex_45.Thm_PI_ScRefExists_WF_proj_mem
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_d7.hex_03.Thm_PI_ZuckTensorWork_Cj_mk_un
import Theorems.hex_b2.hex_b3.Thm_PI_ZuckTensorWork_Cj_un_mk
import Theorems.hex_24.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_congr
import Theorems.hex_81.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_first_index_val
import Theorems.hex_84.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_first_ne_last_index
import Theorems.hex_92.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_first_ne_middle_index
import Theorems.hex_84.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iL_ne_iM
import Theorems.hex_ad.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iL_val
import Theorems.hex_a8.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iM_inj
import Theorems.hex_55.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iM_ne_iL
import Theorems.hex_35.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iM_val
import Theorems.hex_e8.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_last_ne_first_index
import Theorems.hex_88.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_lift_iL
import Theorems.hex_8d.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_lift_iM
import Theorems.hex_22.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_lifted_vector_first
import Theorems.hex_3f.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_middle_ne_first_index
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
import Theorems.hex_e4.hex_f1.Thm_WlocSk_HM_Grp_val_mul
import Theorems.hex_cd.hex_93.Thm_WlocSk_HM_Grp_val_one
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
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
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.wI_val
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.xI_val
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.yI_val
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.zI_val
attribute [local simp] Formalism.L2.SG.Pf.KppLoc.rv_val
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_f
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_inl
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_w
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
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
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_e
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_f
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_w
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_z
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
attribute [local simp] PI.ZuckTensorWork.Cj.mk_un
attribute [local simp] PI.ZuckTensorWork.Cj.un_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.first_index_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.first_ne_last_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.first_ne_middle_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iL_ne_iM
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iL_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iM_inj
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iM_ne_iL
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iM_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.last_ne_first_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.lift_iL
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.lift_iM
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.lifted_vector_first
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.middle_ne_first_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww


set_option autoImplicit false
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] (p : ι → Prop) [DecidablePred p]
def Sub : Subgroup (∀ i, G i) where
  carrier := {γ | ∀ i, ¬ p i → γ i = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun ha hb i hi => by simp [Pi.mul_apply, ha i hi, hb i hi]
  inv_mem' := fun ha i hi => by simp [Pi.inv_apply, ha i hi]
def proj : (∀ i, G i) →* (∀ i, G i) where
  toFun := fun γ i => if p i then γ i else 1
  map_one' := by funext i; split_ifs <;> rfl
  map_mul' := fun a b => by funext i; simp only [Pi.mul_apply]; split_ifs <;> simp
theorem proj_apply (γ : ∀ i, G i) (i : ι) : proj p γ i = if p i then γ i else 1 := rfl
theorem proj_mem (γ : ∀ i, G i) : proj p γ ∈ Sub p :=
  fun i hi => by rw [proj_apply, if_neg hi]
theorem proj_of_mem {γ : ∀ i, G i} (h : γ ∈ Sub p) : proj p γ = γ := by
  funext i
  rw [proj_apply]
  split_ifs with hi
  · rfl
  · exact (h i hi).symm
theorem proj_eq_one_of {q : ι → Prop} {b : ∀ i, G i} (hb : b ∈ Sub q) (hpq : ∀ i, p i → ¬ q i) : proj p b = 1 := by
  funext i
  rw [proj_apply, Pi.one_apply]
  split_ifs with hi
  · exact hb i (hpq i hi)
  · rfl
variable {p}
end Gen
section Res
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) [Fintype H]
def res (A : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ H :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun h => A.coeff (h : G))
variable {H}
end Res
section Dlev
open Classical
open NumberField Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.RowDictPf
  Formalism.L2.SG.Pf.RedBasicsPf PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
theorem gj_mem_wB (j : Fin 2) (v : D.nd.PlG j) :
    ((D.host.g j : ℕ) : 𝓞 X.B.I.E) ∈ (wB X (D.naut.plGw j v)).asIdeal := by
  show RingOfIntegers.mapRingEquiv X.ιE ((D.host.g j : ℕ) : 𝓞 X.B.I.E) ∈ (D.naut.plGw j v).asIdeal
  rw [map_natCast]; exact D.naut.plGw_over j v
theorem ker_part (j : Fin 2) (z : KSub X.B.I) :
    (∀ v : D.nd.PlG j, rhoX X z ⟨j, v⟩ = 1) ↔ (z : X.B.I.Gf) ∈ X.B.I.Kg (D.host.g j) := by
  constructor
  · intro h
    refine Formalism.L2.SG.Pf.AllRowsRedKer.redKerP_holds X j _ z.2 fun v => ?_
    have := goodAt_rhoX X z ⟨j, v⟩
    rw [h v] at this
    simpa using this
  · intro hz v
    apply Units.ext
    rw [rhoX_apply, rhoB_val, Units.val_one]
    refine matB_eq (redBX X ⟨j, v⟩) z.2 (redMatB_one_of (redBX X ⟨j, v⟩) fun i => ?_)
    obtain ⟨w, hw, hxw⟩ := hz.2 _ (DictLat.iv_mem X.B.I ((redBX X ⟨j, v⟩).hb.1 i))
    have e2 : X.B.I.fmat z *ᵥ iv X.B.I ((redBX X ⟨j, v⟩).b i) - iv X.B.I ((redBX X ⟨j, v⟩).b i) =
        (X.B.I.fmat z - 1) *ᵥ iv X.B.I ((redBX X ⟨j, v⟩).b i) := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [e2, hxw]
    have hg : ((D.host.g j : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) =
        Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) ((((D.host.g j : ℕ) : 𝓞 X.B.I.E)) : X.B.I.E) := by simp
    rw [hg]
    exact smul_mem X.B.I _ (gj_mem_wB X j v) hw
theorem part_iff_j (k : Fin 2) (x y : KSub X.B.I) :
    proj (fun kv : (Σ k', D.nd.PlG k') => ¬ kv.1 = k) (rhoX X x) =
      proj (fun kv : (Σ k', D.nd.PlG k') => ¬ kv.1 = k) (rhoX X y) ↔
      ((x⁻¹ * y : KSub X.B.I) : X.B.I.Gf) ∈ X.B.I.Kg (D.host.g (1 - k)) := by
  have hfin : ∀ a : Fin 2, ¬ a = k ↔ a = 1 - k := by
    intro a
    fin_cases a <;> fin_cases k <;> decide
  rw [← ker_part X (1 - k) (x⁻¹ * y)]
  constructor
  · intro h v
    have hv := congrFun h ⟨1 - k, v⟩
    rw [proj_apply, proj_apply, if_pos ((hfin _).2 rfl), if_pos ((hfin _).2 rfl)] at hv
    rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hv, inv_mul_cancel]
  · intro h
    funext ⟨k', v⟩
    simp only [proj_apply]
    by_cases hk : k' = k
    · rw [if_neg (not_not.2 hk), if_neg (not_not.2 hk)]
    · obtain rfl : k' = 1 - k := (hfin k').1 hk
      rw [if_pos hk, if_pos hk]
      have hv := h v
      rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, inv_mul_eq_one] at hv
      exact hv
theorem part_iff_k (k : Fin 2) (x y : KSub X.B.I) :
    proj (fun kv : (Σ k', D.nd.PlG k') => kv.1 = k) (rhoX X x) =
      proj (fun kv : (Σ k', D.nd.PlG k') => kv.1 = k) (rhoX X y) ↔
      ((x⁻¹ * y : KSub X.B.I) : X.B.I.Gf) ∈ X.B.I.Kg (D.host.g k) := by
  rw [← ker_part X k (x⁻¹ * y)]
  constructor
  · intro h v
    have hv := congrFun h ⟨k, v⟩
    rw [proj_apply, proj_apply, if_pos rfl, if_pos rfl] at hv
    rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hv, inv_mul_cancel]
  · intro h
    funext ⟨k', v⟩
    simp only [proj_apply]
    by_cases hk : k' = k
    · subst hk
      rw [if_pos rfl, if_pos rfl]
      have hv := h v
      rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, inv_mul_eq_one] at hv
      exact hv
    · rw [if_neg hk, if_neg hk]
open Classical in

def redD (k : Fin 2) : X.B.I.RedDatum (D.host.g (1 - k) ^ 1) (D.host.g k ^ 1) where
  G₁ := ↥(Sub (fun kv : (Σ k', D.nd.PlG k') => ¬ kv.1 = k))
  G₂ := ↥(Sub (fun kv : (Σ k', D.nd.PlG k') => kv.1 = k))
  fin₁ := Fintype.ofFinite _
  fin₂ := Fintype.ofFinite _
  red := fun x => if hx : x ∈ X.B.I.Kset then
    (⟨proj _ (rhoX X ⟨x, hx⟩), proj_mem _ _⟩, ⟨proj _ (rhoX X ⟨x, hx⟩), proj_mem _ _⟩) else 1
  red_mul := fun x hx y hy => by
    have hxy : x * y ∈ X.B.I.Kset := Formalism.L2.SG.Pf.unitaryCongruence.K_mul X.B.I hx hy
    simp only [dif_pos hx, dif_pos hy, dif_pos hxy]
    have e : (⟨x * y, hxy⟩ : KSub X.B.I) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e]
    ext <;> simp [map_mul]
  red_surj := fun ab => by
    obtain ⟨a, b⟩ := ab
    have hS := Formalism.L2.SG.Pf.AllRowsAdd.hS_X X
    have hm : ((sec hS ((a : G0g D.nd) * (b : G0g D.nd)) : KSub X.B.I) : X.B.I.Gf) ∈ X.B.I.Kset := (sec hS _).2
    refine ⟨(sec hS ((a : G0g D.nd) * (b : G0g D.nd)) : X.B.I.Gf), hm, ?_⟩
    rw [dif_pos hm]
    have e : (⟨(sec hS ((a : G0g D.nd) * (b : G0g D.nd)) : X.B.I.Gf), (sec hS _).2⟩ : KSub X.B.I) =
        sec hS ((a : G0g D.nd) * (b : G0g D.nd)) := rfl
    rw [e, rho_sec]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show proj _ ((a : G0g D.nd) * (b : G0g D.nd)) = (a : G0g D.nd)
      rw [map_mul, proj_of_mem _ a.2,
        proj_eq_one_of _ b.2 (fun (i : Σ k' : Fin 2, D.nd.PlG k') (hi : ¬ i.1 = k) h => hi h), mul_one]
    · show proj _ ((a : G0g D.nd) * (b : G0g D.nd)) = (b : G0g D.nd)
      rw [map_mul, proj_of_mem _ b.2,
        proj_eq_one_of _ a.2 (fun (i : Σ k' : Fin 2, D.nd.PlG k') (hi : i.1 = k) h => h hi), one_mul]
  red_fib₁ := fun x hx y hy => by
    simp only [dif_pos hx, dif_pos hy, pow_one]
    rw [Subtype.ext_iff]
    exact part_iff_j X k ⟨x, hx⟩ ⟨y, hy⟩
  red_fib₂ := fun x hx y hy => by
    simp only [dif_pos hx, dif_pos hy, pow_one]
    rw [Subtype.ext_iff]
    exact part_iff_k X k ⟨x, hx⟩ ⟨y, hy⟩
end Dlev
section Cyl
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
variable {D : D7}
def Gt (k : Fin 2) (t : Tup D k) (kv : Σ k' : Fin 2, D.nd.PlG k') :
    MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :=
  if kv.1 = k then D.ntypes.eSer kv.1 (Function.update (0 : Tup2 D) k t kv.1 kv.2) else 1
end Cyl
section Char
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
def Fv (kv : Σ k : Fin 2, D.nd.PlG k) : MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :=
  MonoidAlgebra.single (P kv) 1 * eJv kv (ψ kv) * MonoidAlgebra.single (P kv)⁻¹ 1
variable (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)
def Ep : MonoidAlgebra ℂ (G0g D.nd) := pA (fun kv => if p kv then Fv P ψ kv else 1)
end Char
section CharIdem
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
  (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)
abbrev cj (γ : G0g D.nd) (kv : Σ k : Fin 2, D.nd.PlG k) : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)) :=
  (((P kv)⁻¹ * γ kv * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))
theorem cj_mul (a b : G0g D.nd) (kv : Σ k : Fin 2, D.nd.PlG k) : cj P (a * b) kv = cj P a kv * cj P b kv := by
  simp only [cj, Pi.mul_apply]
  rw [← Units.val_mul]
  congr 1
  group
theorem cj_one (kv : Σ k : Fin 2, D.nd.PlG k) : cj P 1 kv = 1 := by
  simp [cj]
def Uj : Subgroup (Sub p : Subgroup (G0g D.nd)) where
  carrier := {a | ∀ kv, p kv → PJ D.R.k (D.R.m / 2 - 1) (cj P (a : G0g D.nd) kv)}
  one_mem' := fun kv _ => by
    show PJ D.R.k (D.R.m / 2 - 1) (cj P 1 kv)
    rw [cj_one]; exact jPred_one _ _
  mul_mem' := fun {a b} ha hb kv hk => by
    show PJ D.R.k (D.R.m / 2 - 1) (cj P ((a : G0g D.nd) * (b : G0g D.nd)) kv)
    rw [cj_mul]; exact Formalism.L2.SG.AllRowsOf.J_mul (ha kv hk) (hb kv hk)
  inv_mem' := fun {a} ha kv hk => by
    show PJ D.R.k (D.R.m / 2 - 1) (cj P ((a : G0g D.nd)⁻¹) kv)
    have h := PJ_inv ((P kv)⁻¹ * (a : G0g D.nd) kv * P kv) (ha kv hk)
    unfold cj
    convert h using 2
    simp only [Pi.inv_apply]
    group
def chij (a : G0g D.nd) : ℂ := ∏ kv, if p kv then ψ kv (phiJ D.R.k (D.R.m / 2 - 1) (cj P a kv)) else 1
def cjc : ℂ := ∏ kv : (Σ k : Fin 2, D.nd.PlG k), if p kv then ((cJ D (D.host.g kv.1) : ℂ))⁻¹ else 1
end CharIdem
section CharIdem2
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
  (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)
end CharIdem2
section Gen2
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]
end Gen2
section Assemble
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsES
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7}
def TS (k : Fin 2) (S : Set (Tup D k)) : Finset (Tup D k) :=
  (Finset.univ.filter (fun a : CV D => tupOf a k ∈ S)).image (fun a => tupOf a k)
end Assemble
section Main
open Classical
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsES
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7} (X : HidaSetting D)
end Main
section Comparison₂
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Comparison₂
end Formalism.L2.SG.Pf.AllRowsPCount


