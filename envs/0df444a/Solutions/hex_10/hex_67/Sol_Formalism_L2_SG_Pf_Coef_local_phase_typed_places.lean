-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.local_phase_typed_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:09.312238+00:00
-- url     : https://prove2.me/submissions/f1aa8f11-ec8f-42f0-a641-b1dbab6e6836

import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseG
import Theorems.hex_81.hex_9d.Thm_Formalism_L2_SG_Pf_Coef_corner_sg
import Theorems.hex_82.hex_28.Thm_Formalism_L2_SG_Pf_Coef_last_row
import Theorems.hex_0c.hex_37.Thm_Formalism_L2_SG_Pf_Coef_sLow_sgT
import Theorems.hex_a7.hex_02.Thm_Formalism_L2_SG_Pf_Coef_sUp_sgT
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_30.hex_dd.Thm_Formalism_L2_SG_Pf_AtPt_adeleInfiniteComponent_apply
import Theorems.hex_f2.hex_7f.Thm_Formalism_L2_SG_Pf_AtPt_adele_ext_components
import Theorems.hex_69.hex_34.Thm_Formalism_L2_SG_Pf_AtPt_cf_cfi
import Theorems.hex_04.hex_c5.Thm_Formalism_L2_SG_Pf_AtPt_cfi_cf
import Theorems.hex_09.hex_d9.Thm_Formalism_L2_SG_Pf_AtPt_fact1
import Theorems.hex_3c.hex_e8.Thm_Formalism_L2_SG_Pf_AtPt_fact2
import Theorems.hex_25.hex_54.Thm_Formalism_L2_SG_Pf_AtPt_fst_proj_algebraMap
import Theorems.hex_ee.hex_5a.Thm_Formalism_L2_SG_Pf_AtPt_fst_proj_symm
import Theorems.hex_5c.hex_6e.Thm_Formalism_L2_SG_Pf_AtPt_glue_map_fst
import Theorems.hex_0b.hex_c2.Thm_Formalism_L2_SG_Pf_AtPt_glue_map_snd
import Theorems.hex_26.hex_87.Thm_Formalism_L2_SG_Pf_AtPt_isLo_conj
import Theorems.hex_f6.hex_c7.Thm_Formalism_L2_SG_Pf_AtPt_isLo_glue
import Theorems.hex_10.hex_57.Thm_Formalism_L2_SG_Pf_AtPt_isLo_map
import Theorems.hex_32.hex_a9.Thm_Formalism_L2_SG_Pf_AtPt_isLo_transpose
import Theorems.hex_50.hex_1b.Thm_Formalism_L2_SG_Pf_AtPt_isUp_conj
import Theorems.hex_b1.hex_4a.Thm_Formalism_L2_SG_Pf_AtPt_isUp_glue
import Theorems.hex_b7.hex_28.Thm_Formalism_L2_SG_Pf_AtPt_isUp_map
import Theorems.hex_51.hex_35.Thm_Formalism_L2_SG_Pf_AtPt_isUp_transpose
import Theorems.hex_16.hex_df.Thm_Formalism_L2_SG_Pf_AtPt_mat_eq
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_SG_Pf_AtPt_ptMat_transpose
import Theorems.hex_eb.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_sgF_sgF
import Theorems.hex_3a.hex_90.Thm_Formalism_L2_SG_Pf_AtPt_sg_map
import Theorems.hex_b3.hex_ff.Thm_Formalism_L2_SG_Pf_AtPt_sg_sq
import Theorems.hex_ad.hex_e3.Thm_Formalism_L2_SG_Pf_AtPt_snd_proj_algebraMap
import Theorems.hex_20.hex_14.Thm_Formalism_L2_SG_Pf_AtPt_snd_proj_symm
import Theorems.hex_e8.hex_db.Thm_Formalism_L2_SG_Pf_AtPt_zhatOM_eq
import Theorems.hex_85.hex_ac.Thm_Formalism_L2_SG_Pf_Coef_cf_mul_cfi
import Theorems.hex_1a.hex_ea.Thm_Formalism_L2_SG_Pf_Coef_phL_of_dec
import Theorems.hex_c6.hex_aa.Thm_Formalism_L2_SG_Pf_Coef_sLow_conj
import Theorems.hex_67.hex_62.Thm_Formalism_L2_SG_Pf_Coef_sLow_map
import Theorems.hex_f4.hex_7a.Thm_Formalism_L2_SG_Pf_Coef_sUp_conj
import Theorems.hex_77.hex_8d.Thm_Formalism_L2_SG_Pf_Coef_sUp_map
import Theorems.hex_06.hex_cf.Thm_Formalism_L2_SG_Pf_Coef_sgLo_eq
import Theorems.hex_7f.hex_ce.Thm_Formalism_L2_SG_Pf_Coef_sgUp_eq
import Theorems.hex_2c.hex_97.Thm_Formalism_L2_SG_Pf_LocOrbCut_val
import Theorems.hex_0e.hex_48.Thm_Formalism_L2_SG_Pf_PCount_isLo_of_uni
import Theorems.hex_d9.hex_ed.Thm_Formalism_L2_SG_Pf_PCount_isUp_of_uni
import Theorems.hex_e5.hex_9a.Thm_Formalism_L2_SG_Pf_PCount_modPt_full
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_82.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_transpose
import Theorems.hex_11.hex_06.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mat_eq
import Theorems.hex_44.hex_8b.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_simpleLow_eq
import Theorems.hex_bb.hex_99.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_simpleUp_eq
import Theorems.hex_0b.hex_63.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_simpleLow_eq
import Theorems.hex_56.hex_7d.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_simpleUp_eq
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_c6.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98
import Theorems.hex_3b.hex_52.Thm_P2M_Formalism_L2_SG_Pf_AtPt_pTau_ne__80f0a71dd28b
import Theorems.hex_36.hex_92.Thm_P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43
import Theorems.hex_f3.hex_75.Thm_P2M_Formalism_L2_SG_Pf_AtPt_sgn_sq__1c3bd76f816e
import Theorems.hex_9c.hex_8c.Thm_P2M_Formalism_L2_SG_Pf_PCount_mm1__454f92efb741
import Theorems.hex_64.hex_85.Thm_P2M_Formalism_L2_SG_Pf_PCount_mm2__f07fe3ac92f7
import Theorems.hex_0a.hex_09.Thm_P2M_Formalism_L2_SG_Pf_PCount_zz1__634f5047cfc8
import Theorems.hex_1c.hex_15.Thm_P2M_Formalism_L2_SG_Pf_PCount_zz2__df25d8625e6f
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
set_option maxHeartbeats 2000000
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution (hA : ∀ p, Agree δ M p) : PhaseLocG M δ u u' F0 what₂ := by
  intro γ w F' L U hrel hgen hN p hMp
  obtain ⟨-, -, hLu, hUu, e⟩ := hN
  have hL' := PCount.isLo_of_uni hLu
  have hU' := PCount.isUp_of_uni hUu
  have hf' : ZhatL (lf D F0) F' * Sg D.host.E D.R.rS = L * ptMat w * U := by rw [← zhatOM_eq]; exact e
  obtain ⟨g, hM⟩ := Option.ne_none_iff_exists'.1 hMp
  have hAg := (hA p).2.2.2.2.2
  rcases hR : (D.s.atP p).split with _ | sg
  · simp only [hM, hR] at hAg
  simp only [hM, hR] at hAg
  obtain ⟨hge, hgq⟩ := hAg
  set Zd : LocDat D := ⟨δ, M, hA⟩ with hZd
  have hq : (sg.q : (D.s.atP p).Fp) ≠ 0 := fun h => sg.q_irr.ne_zero (Subtype.ext h)
  set φ1 := (p1 sg.e).comp (D.s.atP p).ιE with hφ1
  set φ2 := (p2 sg.e).comp (D.s.atP p).ιE with hφ2
  have hcc : ∀ a, cf Zd p a * cfi Zd p a = 1 := cf_cfi Zd p
  have hcc' : ∀ a, cfi Zd p a * cf Zd p a = 1 := cfi_cf Zd p

  have hY1 : (CntLocal.ZZP (M := M) δ u u' p (ZhatL (lf D F0) F') * sgnP p).map (p1 sg.e) =
      (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p)) *
        ((sg.q : (D.s.atP p).Fp)⁻¹ • (Matrix.diagonal (cf Zd p) * (ptMat w).map φ1 * Matrix.diagonal (cf Zd p))) *
        (Matrix.diagonal (cfi Zd p) * U.map φ1 * Matrix.diagonal (cf Zd p)) -
      (-(((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) / (sg.q : (D.s.atP p).Fp)) • Ecorner D.R.rS := by
    rw [PCount.zz1' Zd p sg hR g hM hge hgq u u' (ZhatL (lf D F0) F'), hf', Matrix.map_mul, Matrix.map_mul,
      fact1 (cf Zd p) (cfi Zd p) hcc']

  have e2 : ((ZhatL (lf D F0) F').map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS =
      (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
        (Sg (D.s.atP p).Fp D.R.rS * (ptMat w).map φ2 * Sg (D.s.atP p).Fp D.R.rS) *
        (Sg (D.s.atP p).Fp D.R.rS * (L.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) := by
    have hA' : ZhatL (lf D F0) F' = L * ptMat w * U * Sg D.host.E D.R.rS := by
      rw [← hf', Matrix.mul_assoc, sg_sq, Matrix.mul_one]
    rw [hA', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, sg_map]
    exact fact2 _ _ _ _ (sg_sq _) (Matrix.diagonal_transpose _) (by rw [← Matrix.transpose_map, ptMat_transpose])
  have hY2 : (CntLocal.ZZP (M := M) δ u u' p (ZhatL (lf D F0) F') * sgnP p).map (p2 sg.e) =
      (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
          Matrix.diagonal (cfi Zd p)) *
        ((-(sg.q : (D.s.atP p).Fp)⁻¹) • (Matrix.diagonal (cf Zd p) *
          (Sg (D.s.atP p).Fp D.R.rS * (ptMat w).map φ2 * Sg (D.s.atP p).Fp D.R.rS) * Matrix.diagonal (cf Zd p))) *
        (Matrix.diagonal (cfi Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (L.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
          Matrix.diagonal (cf Zd p)) -
      ((((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) / (sg.q : (D.s.atP p).Fp)) • Ecorner D.R.rS := by
    rw [PCount.zz2' Zd p sg hR g hM hge hgq u u' (ZhatL (lf D F0) F'), e2, fact1 (cf Zd p) (cfi Zd p) hcc']
  have hm1 := PCount.mm1' Zd p sg hR g hM hge hgq (D.mem u).A.T (D.mem u').A.T w
  have hm2 := PCount.mm2' Zd p sg hR g hM hge hgq (D.mem u).A.T (D.mem u').A.T w
  have hl1 : IsLo (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p)) :=
    isLo_conj (isLo_map φ1 hL') _ _ hcc
  have hr1 : IsUp (Matrix.diagonal (cfi Zd p) * U.map φ1 * Matrix.diagonal (cf Zd p)) :=
    isUp_conj (isUp_map φ1 hU') _ _ hcc'
  have hl2 : IsLo (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
      Matrix.diagonal (cfi Zd p)) :=
    isLo_conj (isLo_conj (isLo_transpose (isUp_map φ2 hU')) _ _ (fun a => sgn_sq' D.R.rS a)) _ _ hcc
  have hr2 : IsUp (Matrix.diagonal (cfi Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (L.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
      Matrix.diagonal (cf Zd p)) :=
    isUp_conj (isUp_conj (isUp_transpose (isLo_map φ2 hL')) _ _ (fun a => sgn_sq' D.R.rS a)) _ _ hcc'
  have hcf0 : ∀ a, cf Zd p a ≠ 0 := fun a h => by have := hcc a; rw [h, zero_mul] at this; exact zero_ne_one this
  have hs0 : ∀ a : Fin (D.R.rS + 1), (-1 : (D.s.atP p).Fp) ^ (D.R.rS - a.val) ≠ 0 :=
    fun a => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  obtain ⟨r1', hr1', e1, hs1⟩ := corner_sg (sgF w) (sgF_sgF w) hl1 hr1
    (M := (sg.q : (D.s.atP p).Fp)⁻¹ • (Matrix.diagonal (cf Zd p) * (ptMat w).map φ1 * Matrix.diagonal (cf Zd p)))
    (fun a b hb => by
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, ptMat_apply', if_neg hb,
        map_zero, mul_zero, zero_mul, smul_eq_mul])
    (-(((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) / (sg.q : (D.s.atP p).Fp))
    (fun _ => by
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, ptMat_apply', if_true,
        smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hq) (mul_ne_zero (mul_ne_zero (hcf0 _) ((map_ne_zero _).2 (pTau_ne' _ _))) (hcf0 _)))
  obtain ⟨r2', hr2', e2', hs2⟩ := corner_sg (sgF w) (sgF_sgF w) hl2 hr2
    (M := (-(sg.q : (D.s.atP p).Fp)⁻¹) • (Matrix.diagonal (cf Zd p) *
      (Sg (D.s.atP p).Fp D.R.rS * (ptMat w).map φ2 * Sg (D.s.atP p).Fp D.R.rS) * Matrix.diagonal (cf Zd p)))
    (fun a b hb => by
      simp only [Sg, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, ptMat_apply', if_neg hb,
        map_zero, mul_zero, zero_mul, smul_eq_mul])
    ((((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) / (sg.q : (D.s.atP p).Fp))
    (fun _ => by
      simp only [Sg, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, ptMat_apply', if_true,
        smul_eq_mul]
      exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hq)) (by have hpt := pTau_ne' w (Fin.last D.R.rS); simp only [Fin.val_last] at hpt; simp [hcf0, hpt]))
  have hδZ : Zd.δ = δ := rfl
  have hm1' := hm1
  rw [hδZ, ← hφ1] at hm1'
  have hm2' := hm2
  rw [hδZ, ← hφ2] at hm2'
  have hY : CntLocal.ZZP (M := M) δ u u' p (ZhatL (lf D F0) F') * sgnP p =
      glue sg.e (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p))
          (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
            Matrix.diagonal (cfi Zd p)) *
        modMat δ (D.mem u).A.T (D.mem u').A.T p w * glue sg.e r1' r2' := by
    have c1eq : (CntLocal.ZZP (M := M) δ u u' p (ZhatL (lf D F0) F') * sgnP p).map (p1 sg.e) =
        (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p)) *
          (modMat δ (D.mem u).A.T (D.mem u').A.T p w).map (p1 sg.e) * r1' := by
      rw [hm1']; exact hY1.trans e1
    have c2eq : (CntLocal.ZZP (M := M) δ u u' p (ZhatL (lf D F0) F') * sgnP p).map (p2 sg.e) =
        (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
            Matrix.diagonal (cfi Zd p)) *
          (modMat δ (D.mem u).A.T (D.mem u').A.T p w).map (p2 sg.e) * r2' := by
      rw [hm2']; exact hY2.trans e2'
    refine mat_eq sg.e ?_ ?_
    · rw [c1eq]; conv_rhs => rw [Matrix.map_mul, Matrix.map_mul, glue_map_fst, glue_map_fst]
    · rw [c2eq]; conv_rhs => rw [Matrix.map_mul, Matrix.map_mul, glue_map_snd, glue_map_snd]
  obtain ⟨w₀, hw₀⟩ := PCount.modPt_full (δ := δ) (D.mem u).A.T (D.mem u').A.T p (hA p).2.1 w
  rw [phL_of_dec M δ (hA p).1 hw₀ (isLo_glue sg.e hl1 hl2) (isUp_glue sg.e hr1' hr2') hY]
  rw [Formalism.MainNotions.LocalOrbitGerms.Cls.simpleLow_eq, Formalism.MainNotions.LocalOrbitGerms.Cls.simpleUp_eq]

  have hx1 : p1 sg.e (Formalism.DoubleCosetMeasures.sLow (glue sg.e (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p))
      (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
        Matrix.diagonal (cfi Zd p))) + Formalism.DoubleCosetMeasures.sUp (glue sg.e r1' r2')) =
      Formalism.DoubleCosetMeasures.sLow (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p)) + Formalism.DoubleCosetMeasures.sUp r1' := by
    rw [map_add, ← sLow_map, ← sUp_map, glue_map_fst, glue_map_fst]
  have hx2 : p2 sg.e (Formalism.DoubleCosetMeasures.sLow (glue sg.e (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p))
      (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
        Matrix.diagonal (cfi Zd p))) + Formalism.DoubleCosetMeasures.sUp (glue sg.e r1' r2')) =
      Formalism.DoubleCosetMeasures.sLow (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose * Sg (D.s.atP p).Fp D.R.rS) *
        Matrix.diagonal (cfi Zd p)) + Formalism.DoubleCosetMeasures.sUp r2' := by
    rw [map_add, ← sLow_map, ← sUp_map, glue_map_snd, glue_map_snd]

  have hyc : ∀ (j : Fin (D.R.rS + 1)) (h : j.val + 1 < D.R.rS + 1), cf Zd p ⟨j.val + 1, h⟩ * cfi Zd p j = yP Zd p :=
    fun j h => cf_mul_cfi Zd p ⟨j.val + 1, h⟩ j rfl
  have hyc' : ∀ (j : Fin (D.R.rS + 1)) (h : j.val + 1 < D.R.rS + 1), cfi Zd p j * cf Zd p ⟨j.val + 1, h⟩ = yP Zd p :=
    fun j h => by rw [mul_comm]; exact cf_mul_cfi Zd p ⟨j.val + 1, h⟩ j rfl
  have hl1s : Formalism.DoubleCosetMeasures.sLow (Matrix.diagonal (cf Zd p) * L.map φ1 * Matrix.diagonal (cfi Zd p)) =
      yP Zd p * φ1 (PairVal.sgLo L) := by
    rw [sLow_conj _ _ _ _ hyc, sLow_map, sgLo_eq]
  have hr1s : Formalism.DoubleCosetMeasures.sUp (Matrix.diagonal (cfi Zd p) * U.map φ1 * Matrix.diagonal (cf Zd p)) =
      yP Zd p * φ1 (PairVal.sgUp U) := by
    rw [sUp_conj _ _ _ _ hyc', sUp_map, sgUp_eq]
  have hl2s : Formalism.DoubleCosetMeasures.sLow (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (U.map φ2).transpose *
      Sg (D.s.atP p).Fp D.R.rS) * Matrix.diagonal (cfi Zd p)) = -(yP Zd p * φ2 (PairVal.sgUp U)) := by
    rw [sLow_conj _ _ _ _ hyc, sLow_sgT, sUp_map, sgUp_eq]; ring
  have hr2s : Formalism.DoubleCosetMeasures.sUp (Matrix.diagonal (cfi Zd p) * (Sg (D.s.atP p).Fp D.R.rS * (L.map φ2).transpose *
      Sg (D.s.atP p).Fp D.R.rS) * Matrix.diagonal (cf Zd p)) = -(yP Zd p * φ2 (PairVal.sgLo L)) := by
    rw [sUp_conj _ _ _ _ hyc', sUp_sgT, sLow_map, sgLo_eq]; ring

  have hpsiR : ∀ x, (M p).psiR x = g.psiF ((p1 sg.e x - p2 sg.e x) / (sg.q : (D.s.atP p).Fp)) := by
    intro x
    unfold Loc.Model.psiR
    rw [hM]
    show g.psiF ((M p).trR g x) = _
    simp only [Loc.Model.trR, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hge, hgq]
    rfl

  have hAgr := (hA p).2.2.2.2.1
  set s := PairVal.sgLo L + PairVal.sgUp U with hsdef
  have hgE : ((gS D : ℕ) : D.host.E) ≠ 0 := by
    have : 0 < gS D := Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
    exact_mod_cast this.ne'
  have hδ : δ p ≠ 0 := (hA p).2.1
  have htgt : (D.s.atP p).psiE ((D.s.atP p).ιE (-(s / ((gS D : ℕ) : D.host.E)))) =
      g.psiF (δ p * (φ1 s + φ2 s) / ((gS D : ℕ) : (D.s.atP p).Fp)) := by
    have h := hAgr ((D.s.atP p).ιE (s / ((gS D : ℕ) : D.host.E)) * algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p))
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hδ, map_one, mul_one, ← map_neg] at h
    rw [← h, g.fractionFieldToGenericStalk_algebraMap_eq, hge, map_mul, AlgEquiv.commutes]
    congr 1
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.algebraMap_apply, RingHom.id_apply]
    rw [← adeleInfiniteComponent_apply, ← adele_ext_components]
    have e1 : p1 sg.e ((D.s.atP p).ιE (s / ((gS D : ℕ) : D.host.E))) = φ1 s / ((gS D : ℕ) : (D.s.atP p).Fp) := by
      show φ1 (s / ((gS D : ℕ) : D.host.E)) = _
      rw [map_div₀, map_natCast]
    have e2 : p2 sg.e ((D.s.atP p).ιE (s / ((gS D : ℕ) : D.host.E))) = φ2 s / ((gS D : ℕ) : (D.s.atP p).Fp) := by
      show φ2 (s / ((gS D : ℕ) : D.host.E)) = _
      rw [map_div₀, map_natCast]
    rw [e1, e2]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring

  have hgp : gpart p = Loc.resChar p := by
    have hmem := (D.s_split p).1 (by rw [hR]; rfl)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    unfold gpart
    by_cases h0 : Loc.resChar p = D.host.g 0
    · rw [if_pos h0, h0]
    · rw [if_neg h0, if_pos (hmem.resolve_left h0), hmem.resolve_left h0]
  have hres : ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) ≠ 0 := by rw [← sg.q_eq]; exact hq
  have hgF : ((gS D : ℕ) : (D.s.atP p).Fp) ≠ 0 := by
    rw [← map_natCast (D.s.atP p).ιF]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos).ne')
  have hu : (D.s.atP p).ιF ((uP p : ℚ) : D.host.F) =
      ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) / ((gS D : ℕ) : (D.s.atP p).Fp) := by
    rw [show ((uP p : ℚ) : D.host.F) = ((gpart p : ℕ) : D.host.F) / ((gS D : ℕ) : D.host.F) by unfold uP; push_cast; ring,
      map_div₀, map_natCast, map_natCast, hgp]
  have hyq : yP Zd p / (sg.q : (D.s.atP p).Fp) = δ p / ((gS D : ℕ) : (D.s.atP p).Fp) := by
    show δ p * (D.s.atP p).ιF ((uP p : ℚ) : D.host.F) / (sg.q : (D.s.atP p).Fp) = _
    rw [hu, sg.q_eq]
    field_simp
  rw [htgt, hpsiR, hx1, hx2, hs1, hs2, hl1s, hr1s, hl2s, hr2s]

  have hpos : ∀ b ∈ w.1, 1 ≤ b.2 := fun b hb => (w.2.1 b hb).2
  obtain ⟨hlast, hst, hsig⟩ := last_row w.1 D.R.rS hpos w.2.2
  have hσv : (sgF w (Fin.last D.R.rS)).val = pSt w.1 D.R.rS := by simp [sgF, hsig]
  have hdf : dfac M δ (D.mem u).A.T (D.mem u').A.T p w = if pSz w.1 D.R.rS = 2 then
      (M p).psiR (tau0 p (D.mem u).A.T (D.mem u').A.T *
        Ring.inverse (blkMod δ (D.mem u).A.T (D.mem u').A.T p D.R.rS 2 (pTau w.1 D.R.rS))) else 1 := by
    unfold dfac
    rw [hR, hlast]
    rcases hs : pSz w.1 D.R.rS with _ | _ | _ | k <;> simp
  have hyP : yP Zd p = δ p / ((gS D : ℕ) : (D.s.atP p).Fp) * (sg.q : (D.s.atP p).Fp) := by
    rw [← hyq]; field_simp
  by_cases h2 : pSz w.1 D.R.rS = 2
  · have hrs : 1 ≤ D.R.rS := by omega
    have hne : sgF w (Fin.last D.R.rS) ≠ Fin.last D.R.rS := fun h => by
      have := congrArg Fin.val h; rw [hσv, Fin.val_last] at this; omega
    have hc : sgF w (Fin.last D.R.rS) ≠ Fin.last D.R.rS ∧ (sgF w (Fin.last D.R.rS)).val + 1 = D.R.rS :=
      ⟨hne, by rw [hσv]; omega⟩
    rw [hdf, if_pos h2, if_pos hc, if_pos hc, hpsiR, ← AddChar.map_add_eq_mul]
    congr 1
    set b := blkMod δ (D.mem u).A.T (D.mem u').A.T p D.R.rS 2 (pTau w.1 D.R.rS) with hb
    have hmb : modMat δ (D.mem u).A.T (D.mem u').A.T p w (Fin.last D.R.rS) (sgF w (Fin.last D.R.rS)) = b := by
      rw [modMat_apply', if_pos rfl, Fin.val_last, h2, show 1 + pSt w.1 D.R.rS = D.R.rS by omega]
    have hX1 : ((sg.q : (D.s.atP p).Fp)⁻¹ • (Matrix.diagonal (cf Zd p) * (ptMat w).map φ1 * Matrix.diagonal (cf Zd p)))
        (Fin.last D.R.rS) (sgF w (Fin.last D.R.rS)) = p1 sg.e b := by
      have h := congrFun (congrFun hm1' (Fin.last D.R.rS)) (sgF w (Fin.last D.R.rS))
      rw [Matrix.map_apply, hmb, if_neg hne, zero_smul, sub_zero] at h
      exact h.symm
    have hX2 : ((-(sg.q : (D.s.atP p).Fp)⁻¹) • (Matrix.diagonal (cf Zd p) *
        (Sg (D.s.atP p).Fp D.R.rS * (ptMat w).map φ2 * Sg (D.s.atP p).Fp D.R.rS) * Matrix.diagonal (cf Zd p)))
        (Fin.last D.R.rS) (sgF w (Fin.last D.R.rS)) = p2 sg.e b := by
      have h := congrFun (congrFun hm2' (Fin.last D.R.rS)) (sgF w (Fin.last D.R.rS))
      rw [Matrix.map_apply, hmb, if_neg hne, zero_smul, sub_zero] at h
      exact h.symm
    have hb1 : p1 sg.e b ≠ 0 := by
      rw [← hX1]
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, ptMat_apply', if_true,
        smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hq) (by have hpt := pTau_ne' w (Fin.last D.R.rS); simp only [Fin.val_last] at hpt; simp [hcf0, hpt])
    have hb2 : p2 sg.e b ≠ 0 := by
      rw [← hX2]
      simp only [Sg, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, ptMat_apply', if_true,
        smul_eq_mul]
      exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hq)) (by have hpt := pTau_ne' w (Fin.last D.R.rS); simp only [Fin.val_last] at hpt; simp [hcf0, hpt])
    have hbu : IsUnit b := by
      have h : IsUnit (sg.e b) := Prod.isUnit_iff.2 ⟨isUnit_iff_ne_zero.2 hb1, isUnit_iff_ne_zero.2 hb2⟩
      exact (isUnit_map_iff sg.e b).1 h
    have hinv1 : p1 sg.e (Ring.inverse b) = (p1 sg.e b)⁻¹ := by
      have h := congrArg (p1 sg.e) (Ring.inverse_mul_cancel b hbu)
      rw [map_mul, map_one] at h
      exact eq_inv_of_mul_eq_one_left h
    have hinv2 : p2 sg.e (Ring.inverse b) = (p2 sg.e b)⁻¹ := by
      have h := congrArg (p2 sg.e) (Ring.inverse_mul_cancel b hbu)
      rw [map_mul, map_one] at h
      exact eq_inv_of_mul_eq_one_left h
    have hqi : Ring.inverse (qE p) = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (sg.q : (D.s.atP p).Fp)⁻¹ := by
      simp only [qE, hR]
      have := Ring.inverse_unit ((Units.mk0 (sg.q : (D.s.atP p).Fp) hq).map
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep).toMonoidHom)
      simpa only [Units.coe_map, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.coe_map_inv,
        Units.val_inv_eq_inv_val] using this
    have ht1 : p1 sg.e (tau0 p (D.mem u).A.T (D.mem u').A.T) =
        -(((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) * (sg.q : (D.s.atP p).Fp)⁻¹ := by
      simp only [tau0, hR, map_mul, fst_proj_symm, hqi, fst_proj_algebraMap]
    have ht2 : p2 sg.e (tau0 p (D.mem u).A.T (D.mem u').A.T) =
        (((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) * (sg.q : (D.s.atP p).Fp)⁻¹ := by
      simp only [tau0, hR, map_mul, snd_proj_symm, hqi, snd_proj_algebraMap]
    rw [hX1, hX2, map_mul, map_mul, ht1, ht2, hinv1, hinv2, hsdef, map_add, map_add, hyP]
    field_simp
    ring
  · have hc : ¬ (sgF w (Fin.last D.R.rS) ≠ Fin.last D.R.rS ∧ (sgF w (Fin.last D.R.rS)).val + 1 = D.R.rS) := by
      rintro ⟨-, h2'⟩
      apply h2
      rw [hσv] at h2'
      omega
    rw [hdf, if_neg h2, if_neg hc, if_neg hc, one_mul]
    congr 1
    rw [hsdef, map_add, map_add, hyP]
    field_simp
    ring
end Formalism.L2.SG.Pf.Coef
