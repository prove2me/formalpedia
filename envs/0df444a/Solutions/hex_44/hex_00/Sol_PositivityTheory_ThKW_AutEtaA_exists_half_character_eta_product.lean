-- Prove2me | solution 1 for PositivityTheory.ThKW.AutEtaA.exists_half_character_eta_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:35.985677+00:00
-- url     : https://prove2.me/submissions/6ce98fae-475f-4e37-82ed-f7cc445ebd1d

import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_8f.hex_48.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaC
import Theorems.hex_52.hex_fe.Thm_PositivityTheory_ThKW_AutEtaA_rI_mul_fin
import Theorems.hex_3d.hex_6d.Thm_PositivityTheory_ThKW_AutEtaA_infPart_rI
import Theorems.hex_02.hex_e4.Thm_PositivityTheory_ThKW_AutEtaA_infPart_fin
import Theorems.hex_ec.hex_00.Thm_PositivityTheory_ThKW_AutEtaA_ev_rI
import Theorems.hex_7b.hex_12.Thm_PositivityTheory_ThKW_AutEtaA_ev_fin
import Theorems.hex_8f.hex_99.Thm_PositivityTheory_ThKW_AutEtaA_piInf_inc
import Theorems.hex_d2.hex_75.Thm_PositivityTheory_ThKW_AutEtaA_eta_real
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_7c.Thm_Formalism_HC_HostAx_eta_eq_neg_one_iff
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_2f.hex_06.Thm_GlobalTheory_EtaProduct_lam_int
import Theorems.hex_80.hex_01.Thm_GlobalTheory_EtaProduct_mem_of_dvd_absNorm
import Theorems.hex_30.hex_a7.Thm_GlobalTheory_EtaProduct_product
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_EtaProduct_proj_three
import Theorems.hex_d6.hex_d5.Thm_GlobalTheory_EtaSignReal_eq_signToCircle
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_HeckeProduct_localIdele_snd_self
import Theorems.hex_e4.hex_bf.Thm_GlobalTheory_HeisLineF_cAF_cAF
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_10.hex_32.Thm_GlobalTheory_InertTrivial_proj_val
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_84.hex_84.Thm_GlobalTheory_LFun_eq_of_not_isSplit
import Theorems.hex_a5.hex_02.Thm_GlobalTheory_LFun_isUnram_iff
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_LFun_normSign_localIdele
import Theorems.hex_16.hex_e6.Thm_GlobalTheory_LFun_not_mem_normGroup_of_inert
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_LFun_valued_complMap
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_NormSum_VacInt_exists_half
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_d4.hex_53.Thm_GlobalTheory_QuadSymbol_eta_eq_neg_one_iff
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_SplitDetCharF_sig_invol
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_13.hex_4c.Thm_Neutral_B1_localIdele_snd_self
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
import Theorems.hex_ed.hex_6b.Thm_P2M_GlobalTheory_SplitDetCharF_af_ext__a8c6760a119d
import Theorems.hex_f3.hex_2d.Thm_PositivityTheory_ThKW_AutEtaA_ev_alg
import Theorems.hex_fa.hex_dd.Thm_PositivityTheory_ThKW_AutEtaA_exists_half
import Theorems.hex_0a.hex_b9.Thm_PositivityTheory_ThKW_AutEtaA_hom_fix
import Theorems.hex_12.hex_ae.Thm_PositivityTheory_ThKW_AutEtaA_int_iff
import Theorems.hex_38.hex_6e.Thm_PositivityTheory_ThKW_AutEtaA_isSplit_of_not_fx
import Theorems.hex_98.hex_6b.Thm_PositivityTheory_ThKW_AutEtaA_not_sq_of_fx
import Theorems.hex_a1.hex_3c.Thm_PositivityTheory_ThKW_AutEtaA_sq_of_split
import Theorems.hex_69.hex_55.Thm_PositivityTheory_ThKW_AutEtaA_wv_apply
import Theorems.hex_9c.hex_68.Thm_PositivityTheory_ThKW_AutEtaA_wv_inc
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open Formalism.IndefR.LiftF Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 1000000
namespace PositivityTheory.ThKW.AutEtaA
theorem _root_.solution {σ : E →ₐ[F] E} {B : Base F E} (hB : B.IsGood σ) {η : (AEF F E)ˣ →* Circle}
    (h1 : IsHeckeCharF η) (h2 : ResEtaF η 1) (h3 : HasExp B.emb η (fun _ => 1)) (h4 : UnramInert σ η)
    {lam : ℕ →* ℂ} (hlam : GoodNorm (sgOF σ) lam)
    (hsq : ∀ n : ℕ, n ≠ 0 → (∀ q : ℕ, q.Prime → InertQF σ q → ¬ q ∣ n) → lam n = (Real.sqrt n : ℂ)) :
    ∃ ε, IsHalfF σ ε ∧ ∀ (x : E) (k : ℕ), x ≠ 0 → (k : ℚ) = |Algebra.norm ℚ x| → ∀ y : (AEF F E)ˣ,
      (y : AEF F E) = (ε + cAF σ ε) * incAF F E x + (1 - (ε + cAF σ ε)) →
        ∃ r : ℝ, 0 < r ∧ (η y : ℂ) * lam k * ∏ v, tauB B v x = r := by
  have hcm := hB.cm
  have : Algebra.IsQuadraticExtension F E := ⟨hcm.2.2.1⟩
  have := hB.unram
  obtain ⟨θ, d, ε, ι, hd0, hσθ, hθθ, hdec, e1, e2, e3, e4, e5, e6⟩ := exists_half hcm
  refine ⟨ε, ⟨e1, e2, e3, e6⟩, ?_⟩
  set J := algebraMap (AF F) (AEF F E) (pairA F 0 ι) with hJdef
  have hc2 : cAF σ ε * cAF σ ε = cAF σ ε := by rw [← map_mul, e1]
  have hJ : J * J = J := by rw [← e4]; linear_combination e1 + hc2 + 2 * e2
  have hrJ : rI F E * J = 0 := rI_mul_fin ι
  have hf : (1 - rI F E - J) * (1 - rI F E - J) = 1 - rI F E - J := by
    linear_combination hJ + rI_idem (F := F) (E := E) + 2 * hrJ
  have evJ : ∀ Q : HeightOneSpectrum (𝓞 E), (Fx σ Q → ev F E Q J = 0) ∧ (¬ Fx σ Q → ev F E Q J = 1) := by
    intro Q
    rw [hJdef, ev_fin]
    rcases e5 (Q.under (𝓞 F)) with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ⟨fun hQ => absurd h6 (not_sq_of_fx hcm hd0 hσθ hθθ hdec hQ), fun _ => by rw [h5, map_one]⟩
    · exact ⟨fun _ => by rw [h5, map_zero],
        fun hQ => absurd (sq_of_split hcm hd0 hσθ hθθ hdec (isSplit_of_not_fx hcm hQ)) h6⟩
  have hker : ∀ y : (AEF F E)ˣ, (∀ Q, Fx σ Q → wv F E Q y = 1) → (η.comp (GlobalTheory.InertTrivial.proj _ hf)) y = 1 := by
    intro y hy
    have hint : ∀ z : (AEF F E)ˣ, (∀ Q, Fx σ Q → wv F E Q z = 1) →
        finPartF F E (GlobalTheory.InertTrivial.proj _ hf z : AEF F E) ∈ intAEF F E := by
      intro z hz
      refine (int_iff _).2 fun Q => ?_
      have hevf : ev F E Q (1 - rI F E - J) = 1 - ev F E Q J := by rw [map_sub, map_sub, map_one, ev_rI, sub_zero]
      rw [GlobalTheory.InertTrivial.proj_val, map_add, map_mul, map_sub (ev F E Q) 1, map_one, hevf]
      by_cases hQ : Fx σ Q
      · rw [(evJ Q).1 hQ]
        simp only [sub_zero, one_mul, sub_self, add_zero]
        exact le_of_eq (hz Q hQ)
      · rw [(evJ Q).2 hQ]
        simp
    have hinf : infPartF F E (1 - rI F E - J) = 0 := by
      rw [map_sub, map_sub, map_one, infPart_rI, hJdef, infPart_fin]
      ring
    refine h4 _ ?_ ?_ (hint y hy) ?_
    · rw [GlobalTheory.InertTrivial.proj_val, map_add, map_mul, map_sub (infPartF F E) 1 (1 - rI F E - J), hinf, map_one]
      ring
    · intro e he
      have hcc : ∀ z, cAF σ (cAF σ z) = z := GlobalTheory.HeisLineF.cAF_cAF σ (GlobalTheory.SplitDetCharF.sig_invol hcm)
      have heJ : e * J = e := by
        rw [← e4]
        rcases e6 e he with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · have : e * cAF σ ε = 0 := by
            have := congrArg (cAF σ) a2
            rwa [map_mul, hcc, map_zero, mul_comm] at this
          linear_combination a1 + this
        · have : e * cAF σ ε = e := by
            have := congrArg (cAF σ) a2
            rwa [map_mul, hcc, mul_comm] at this
          linear_combination a1 + this
      obtain ⟨he1, he2, v, ε', ⟨α, hα, -, -⟩, he3⟩ := he
      have her : e * rI F E = 0 := by
        have h0 : e = e * algebraMap (AF F) (AEF F E) ε' := by rw [← he3]; linear_combination -he1 - he2
        rw [h0, mul_assoc, mul_comm (algebraMap _ _ ε'), hα, rI_mul_fin, mul_zero]
      rw [GlobalTheory.InertTrivial.proj_val]
      linear_combination (1 - (y : AEF F E)) * her + (1 - (y : AEF F E)) * heJ
    · rw [← map_inv]
      exact hint _ fun Q hQ => by rw [map_inv, hy Q hQ, inv_one]
  have hgen : ∀ P, Fx σ P → ∃ z, wv F E P z = WithZero.exp (-1 : ℤ) ∧ (∀ Q, Q ≠ P → wv F E Q z = 1) ∧
      ((η.comp (GlobalTheory.InertTrivial.proj _ hf)) z : ℂ) = -1 := by
    intro P hP
    have hns : ¬ Formalism.MainNotions.SchurIrreducible.IsSplit (E := E) (P.under (𝓞 F)) := fun hs =>
      not_sq_of_fx hcm hd0 hσθ hθθ hdec hP (sq_of_split hcm hd0 hσθ hθθ hdec hs)
    have hu : Formalism.MainNotions.SchurIrreducible.IsUnram (E := E) (P.under (𝓞 F)) :=
      GlobalTheory.LFun.isUnram_iff.2 fun w _ => Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 F)
    let π : (Fv F (P.under (𝓞 F)))ˣ := Formalism.L2.Host.atFin (P.under (𝓞 F)) (Formalism.L2.Host.unif (P.under (𝓞 F)))
    let a : (AF F)ˣ := Neutral.B1.localIdele F (P.under (𝓞 F)) π
    have ha1 : (a : AF F).2 (P.under (𝓞 F)) = π := Neutral.B1.localIdele_snd_self F (P.under (𝓞 F)) π
    have ha2 : ∀ u, u ≠ P.under (𝓞 F) → (a : AF F).2 u = 1 := fun u hu' => Pi.mulSingle_eq_of_ne hu' _
    have hι : evalV F (P.under (𝓞 F)) ι = 0 := by
      rcases e5 (P.under (𝓞 F)) with ⟨-, h6⟩ | ⟨h5, -⟩
      · exact absurd h6 (not_sq_of_fx hcm hd0 hσθ hθθ hdec hP)
      · exact h5
    refine ⟨idFF F E a, ?_, fun Q hQ => ?_, ?_⟩
    · rw [wv_apply]
      change Valued.v (ev F E P (algebraMap (AF F) (AEF F E) (a : AF F))) = _
      rw [ev_alg]
      change Valued.v (complMap rfl ((a : AF F).2 (P.under (𝓞 F)))) = _
      rw [ha1, valued_complMap rfl π.ne_zero, GlobalTheory.LFun.isUnram_iff.1 hu P rfl, pow_one]
      exact Formalism.L2.Host.unif_spec (P.under (𝓞 F))
    · have hQv : Q.under (𝓞 F) ≠ P.under (𝓞 F) := fun h => hQ (GlobalTheory.LFun.eq_of_not_isSplit hns h rfl)
      rw [wv_apply]
      change Valued.v (ev F E Q (algebraMap (AF F) (AEF F E) (a : AF F))) = _
      rw [ev_alg]
      change Valued.v (complMap rfl ((a : AF F).2 (Q.under (𝓞 F)))) = _
      rw [ha2 _ hQv, map_one, map_one]
    · have hsnd : (0 + ι) * ((a : AF F).2 - 1) = 0 := by
        refine GlobalTheory.SplitDetCharF.af_ext' F fun u => ?_
        rw [map_mul, map_sub, map_one, map_add, map_zero, zero_add]
        by_cases hu' : u = P.under (𝓞 F)
        · rw [hu', hι, zero_mul]
        · rw [show evalV F u (a : AF F).2 = 1 from ha2 u hu', sub_self, mul_zero]
      have hprod : (pairA F 1 0 + pairA F 0 ι) * ((a : AF F) - 1) = 0 :=
        Prod.ext (show (1 + 0) * ((a : AF F).1 - 1) = 0 by
          rw [show (a : AF F).1 = 1 from rfl]; ring) hsnd
      have hz : (rI F E + J) * (algebraMap (AF F) (AEF F E) (a : AF F) - 1) = 0 := by
        rw [rI, hJdef, ← map_add, ← map_one (algebraMap (AF F) (AEF F E)), ← map_sub, ← map_mul, hprod, map_zero]
      have hpz : GlobalTheory.InertTrivial.proj _ hf (idFF F E a) = idFF F E a := by
        refine Units.ext ?_
        rw [GlobalTheory.InertTrivial.proj_val]
        change (1 - rI F E - J) * algebraMap (AF F) (AEF F E) (a : AF F) + (1 - (1 - rI F E - J)) =
          algebraMap (AF F) (AEF F E) (a : AF F)
        linear_combination -hz
      show ((η (GlobalTheory.InertTrivial.proj _ hf (idFF F E a)) : Circle) : ℂ) = -1
      rw [hpz]
      obtain ⟨⟨η₀, h0⟩, hres⟩ := h2
      rw [hres η₀ h0 a, pow_one, GlobalTheory.EtaSignReal.eq_signToCircle η₀ h0, MonoidHom.comp_apply,
        GlobalTheory.LFun.normSign_localIdele, GlobalTheory.QuadSymbol.eta_eq_neg_one_iff.2
          (GlobalTheory.LFun.not_mem_normGroup_of_inert hcm.2.2.1 hns hu (Formalism.L2.Host.unif_spec (P.under (𝓞 F))))]
      change ((if (-1 : ℤˣ) = 1 then (1 : Circle) else -1 : Circle) : ℂ) = -1
      rw [if_neg (by decide)]
      simp
  have hlamP : ∀ P : HeightOneSpectrum (𝓞 E),
      (Fx σ P → lam (Ideal.absNorm P.asIdeal) = -(Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ)) ∧
      (¬ Fx σ P → lam (Ideal.absNorm P.asIdeal) = (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ)) := fun P =>
    ⟨fun hP => by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact ((hlam.2 P.asIdeal P.isMaximal (Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot)).2 hP).1,
    fun hP => hsq _ (fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)) fun q hq hi hd =>
      hP (hi P.asIdeal P.isMaximal (GlobalTheory.EtaProduct.mem_of_dvd_absNorm P hq hd))⟩
  have lam_int : ∀ (u : 𝓞 E) (k : Eˣ), (k : E) = u → lam (Ideal.absNorm (Ideal.span {u})) =
      ((η.comp (GlobalTheory.InertTrivial.proj _ hf)) (Units.map (incAF F E).toMonoidHom k) : ℂ) *
        (Real.sqrt (Ideal.absNorm (Ideal.span {u})) : ℂ) :=
    fun u k hk => hom_fix (Fx σ) (wv F E) (Units.map (incAF F E).toMonoidHom) (η.comp (GlobalTheory.InertTrivial.proj _ hf)) lam
      (fun Q k => wv_inc Q k) hker hgen hlamP u k hk
  have product : ∀ k : Eˣ, (η (GlobalTheory.InertTrivial.proj J hJ (Units.map (incAF F E).toMonoidHom k)) : ℂ) *
      ((η.comp (GlobalTheory.InertTrivial.proj _ hf)) (Units.map (incAF F E).toMonoidHom k) : ℂ) *
      ∏ w, tauB B w k / (‖tauB B w k‖ : ℂ) = 1 := by
    intro k
    have e0 := congrArg η (GlobalTheory.EtaProduct.proj_three (rI_idem (F := F) (E := E)) hJ hrJ hf
      (Units.map (incAF F E).toMonoidHom k))
    rw [h1.2 k, η.map_mul, η.map_mul] at e0
    have e1' := congrArg (fun z : Circle => (z : ℂ)) e0
    simp only [Circle.coe_mul, Circle.coe_one] at e1'
    have er := eta_real h3 (Units.map (incAF F E).toMonoidHom k)
    have hk' : ((Units.map (incAF F E).toMonoidHom k : (AEF F E)ˣ) : AEF F E) = incAF F E (k : E) := rfl
    rw [hk'] at er
    simp only [piInf_inc] at er
    rw [show ∏ w, tauB B w k / (‖tauB B w k‖ : ℂ) =
      (η (GlobalTheory.InertTrivial.proj (rI F E) rI_idem (Units.map (incAF F E).toMonoidHom k)) : ℂ) from er.symm]
    exact e1'.symm
  intro x k hx hk y hy
  obtain ⟨u, z, hz, e⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hzE : (z : E) ≠ 0 := by simpa using hz0
  have e' : x * (z : E) = u := by rw [← e]; exact div_mul_cancel₀ _ hzE
  have huE : (u : E) ≠ 0 := e' ▸ mul_ne_zero hx hzE
  have hN : ∀ a : 𝓞 E, ((Ideal.absNorm (Ideal.span {a}) : ℕ) : ℚ) = |Algebra.norm ℚ (a : E)| := fun a => by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs, Int.cast_abs]
  have hk' : k * Ideal.absNorm (Ideal.span {z}) = Ideal.absNorm (Ideal.span {u}) := by
    have : ((k * Ideal.absNorm (Ideal.span {z}) : ℕ) : ℚ) = (Ideal.absNorm (Ideal.span {u}) : ℕ) := by
      rw [Nat.cast_mul, hN, hN, hk, ← e', map_mul, abs_mul]
    exact_mod_cast this
  have nz : Ideal.absNorm (Ideal.span {z}) ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using hz0
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hx (by simpa using hk.symm)
  have l1 := lam_int u (Units.mk0 _ huE) rfl
  have l2 := lam_int z (Units.mk0 _ hzE) rfl
  have eu : Units.mk0 _ huE = Units.mk0 x hx * Units.mk0 _ hzE := Units.ext e'.symm
  rw [← hk', map_mul, l2, eu, map_mul, map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
    Circle.coe_mul] at l1
  have l3 : lam k = ((η.comp (GlobalTheory.InertTrivial.proj _ hf)) (Units.map (incAF F E).toMonoidHom (Units.mk0 x hx)) : ℂ) *
      (Real.sqrt k : ℂ) := by
    refine mul_right_cancel₀ (l2 ▸ hlam.1 _ nz) (l1.trans ?_)
    ring
  have p := product (Units.mk0 x hx)
  have ey : GlobalTheory.InertTrivial.proj J hJ (Units.map (incAF F E).toMonoidHom (Units.mk0 x hx)) = y :=
    Units.ext (by rw [GlobalTheory.InertTrivial.proj_val, hy, e4]; rfl)
  rw [ey, Units.val_mk0, Finset.prod_div_distrib, ← Complex.ofReal_prod] at p
  have hp : 0 < ∏ w, ‖tauB B w x‖ := Finset.prod_pos fun w _ => norm_pos_iff.2 ((map_ne_zero _).2 hx)
  refine ⟨Real.sqrt k * ∏ w, ‖tauB B w x‖, mul_pos (Real.sqrt_pos.2 (by positivity)) hp, ?_⟩
  have hp' : ((∏ w, ‖tauB B w x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← mul_div_assoc, div_eq_one_iff_eq hp'] at p
  rw [l3, Complex.ofReal_mul, ← p]
  ring
end PositivityTheory.ThKW.AutEtaA
