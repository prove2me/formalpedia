-- Prove2me | Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T18:20:25.264872+00:00
-- url     : https://prove2.me/theorems/657bf1b4-d035-5105-9f61-1bb921b570eb
-- title:
--   Two Class Frame Has Level Setting
-- statement:
--   Definitions and structural lemmas for Two Class Frame Has Level Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TwoClassFrameHasLevelSetting.lean

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOkEig
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_f3.Thm_Formalism_DivisionValues_exponent_index_lattice_coe_natCast
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_ExpFrame_GLInhab_grp_oneVec
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_ExpFrame_GLInhab_oneVec_ne_zero
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.L2.DIV Formalism.ConjugateSelfDual Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory.ExpFrame.GLInhab (oneVec oneVec_ne_zero grp_oneVec one_mem_dualWeyl)
namespace GlobalTheory.ExpFrame.Inhab
variable (l : ℕ) [Fact l.Prime]
def embZ : ℤ_[l] →+* PadicAlgCl l := (algebraMap ℚ_[l] (PadicAlgCl l)).comp (algebraMap ℤ_[l] ℚ_[l])
def twoFrame (N : ℕ) : Frame l Unit N where
  O := ℤ_[l]
  emb := embZ l
  G := GL (Fin N) ℤ_[l] × Multiplicative (ZMod 2)
  Γ := ⊥
  K := (MonoidHom.snd _ _).ker
  kap := MonoidHom.pi fun _ => (MonoidHom.fst _ _).comp (Subgroup.subtype _)
  chi := Matrix.GeneralLinearGroup.det.comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _))
  I := Unit
  tr _ := {(1, Multiplicative.ofAdd 1)}
  cst _ := 1
def sg (e : ℤˣ) (a : Multiplicative (ZMod 2)) : PadicAlgCl l := ((e ^ (Multiplicative.toAdd a) : ℤˣ) : ℤ)
def act (N : ℕ) (mu : Unit → ℕ → ℕ) (g : GL (Fin N) ℤ_[l]) : Module.End (PadicAlgCl l) (NablaT (PadicAlgCl l) N mu) :=
  embZ l (Matrix.GeneralLinearGroup.det g : ℤ_[l]ˣ) • grp (PadicAlgCl l) N mu fun _ => Matrix.GeneralLinearGroup.map (embZ l) g
def HasLevelSetting {ι : Type} [DecidableEq ι] {N : ℕ} (F : Frame l ι N) (lam : ι → ℕ → ℕ) (θ : F.I → PadicAlgCl l) : Prop :=
  ∃ (jK : F.K →* alg F.O N lam) (_ : Module F.T (Forms F.O (A := alg F.O N lam) F.Γ jK (NablaT F.O N lam)))
    (_ : IsScalarTower F.O F.T (Forms F.O (A := alg F.O N lam) F.Γ jK (NablaT F.O N lam))) (m : Ideal F.T),
      m.IsPrime ∧ F.IsJ lam jK ∧ F.IsHecke lam jK (NablaT F.O N lam) ∧ F.Over θ m
def plc : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal :=
    { carrier := {x | ‖algebraMap ℚ (PadicAlgCl l) (x : ℚ)‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective c
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
        have : ‖algebraMap ℚ (PadicAlgCl l) ((Rat.ringOfIntegersEquiv.symm n : 𝓞 ℚ) : ℚ)‖ ≤ 1 := by
          rw [eq_intCast Rat.ringOfIntegersEquiv.symm n]
          simpa using IsUltrametricDist.norm_intCast_le_one (PadicAlgCl l) n
        exact mul_lt_one_of_nonneg_of_lt_one_right this (norm_nonneg _) hx }
  isPrime := by
    have hle : ∀ c : 𝓞 ℚ, ‖algebraMap ℚ (PadicAlgCl l) (c : ℚ)‖ ≤ 1 := fun c => by
      obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective c
      rw [eq_intCast Rat.ringOfIntegersEquiv.symm n]
      simpa using IsUltrametricDist.norm_intCast_le_one (PadicAlgCl l) n
    refine ⟨fun h => ?_, fun {x y} h => ?_⟩
    · have : (1 : 𝓞 ℚ) ∈ _ := h ▸ Submodule.mem_top
      change ‖algebraMap ℚ (PadicAlgCl l) ((1 : 𝓞 ℚ) : ℚ)‖ < 1 at this
      simp at this
    · change ‖algebraMap ℚ (PadicAlgCl l) ((x * y : 𝓞 ℚ) : ℚ)‖ < 1 at h
      by_contra hc
      push Not at hc
      have h1 : ‖algebraMap ℚ (PadicAlgCl l) (x : ℚ)‖ = 1 := le_antisymm (hle x) (not_lt.1 hc.1)
      have h2 : ‖algebraMap ℚ (PadicAlgCl l) (y : ℚ)‖ = 1 := le_antisymm (hle y) (not_lt.1 hc.2)
      simp only [map_mul, norm_mul, h1, h2] at h
      simp at h
  ne_bot := by
    intro h
    have : ((l : ℕ) : 𝓞 ℚ) ∈ (⊥ : Ideal (𝓞 ℚ)) := by
      rw [← h]
      change ‖algebraMap ℚ (PadicAlgCl l) (((l : ℕ) : 𝓞 ℚ) : ℚ)‖ < 1
      have e : algebraMap ℚ (PadicAlgCl l) (((l : ℕ) : 𝓞 ℚ) : ℚ) = algebraMap ℚ_[l] (PadicAlgCl l) (l : ℚ_[l]) := by simp
      rw [e, norm_algebraMap']
      exact Padic.norm_p_lt_one
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast (Ideal.mem_bot.1 this))
def line : CSD ℚ where
  Cl := Unit
  V := ℚ
  ιV := Unit
  bV := Module.Basis.singleton Unit ℚ
  pair := LinearMap.mk₂'ₛₗ _ _ (fun a b => a * b) (fun _ _ _ => add_mul _ _ _)
    (fun c a b => by simp [mul_assoc]) (fun _ _ _ => mul_add _ _ _) (fun c a b => by simp [mul_left_comm])
  Gam := fun _ => Unit
  ρ := fun _ => 1
  Nab := fun _ => Submodule.span (𝓞 ℚ) {1}
  Del := fun _ => Submodule.span (𝓞 ℚ) {1}
def dat (ev : ℕ → ℤ) : BlockDat ℚ Unit Unit where
  S := line
  r := 1
  Pl := Unit
  pl := id
  q _ := 2
  n := 3
  t := 2
  op i := (ev i.2 : ℚ) • 1
  bl := [fun _ => 1]
def scFrame (ev : ℕ → ℤ) : Frame l Unit 3 where
  O := ℤ_[l]
  emb := embZ l
  G := GL (Fin 3) ℤ_[l]
  Γ := ⊥
  K := ⊤
  kap := MonoidHom.pi fun _ => (⊤ : Subgroup (GL (Fin 3) ℤ_[l])).subtype
  chi := 1
  I := Fin 3
  tr _ := {1}
  cst i := (ev (i + 1) : ℤ_[l])
def cc : NablaT (PadicAlgCl l) 3 (fun (_ : Unit) _ => 0) →ₗ[PadicAlgCl l] PadicAlgCl l :=
  (MvPolynomial.lcoeff (PadicAlgCl l) 0).comp ((Submodule.subtype _).comp
    (PiTensorProduct.subsingletonEquiv (R := PadicAlgCl l)
      (s := fun _ : Unit => Formalism.GradedWeylDivisibility.dualWeyl (PadicAlgCl l) 3 3 (res 3 (fun _ : ℕ => 0))) ()).toLinearMap)
theorem cc_tprod (x : Unit → Formalism.GradedWeylDivisibility.dualWeyl (PadicAlgCl l) 3 3 (res 3 (fun _ : ℕ => 0))) :
    cc l (PiTensorProduct.tprod _ x) = MvPolynomial.coeff 0 (x ()).1 := by
  change MvPolynomial.coeff 0 (PiTensorProduct.subsingletonEquiv (R := PadicAlgCl l)
      (s := fun _ : Unit => Formalism.GradedWeylDivisibility.dualWeyl (PadicAlgCl l) 3 3 (res 3 (fun _ : ℕ => 0))) () (PiTensorProduct.tprod _ x)).1 = _
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
theorem cc_one : cc l (oneVec l 3) = 1 := by
  rw [oneVec, cc_tprod]; simp
theorem one_mem_int : (1 : MvPolynomial (Fin 3 × Fin 3) ℤ_[l]) ∈ Formalism.GradedWeylDivisibility.dualWeyl ℤ_[l] 3 3 (res 3 (fun _ : ℕ => 0)) := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · have h0 : res 3 (fun _ : ℕ => 0) = 0 := rfl
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule, h0]
    exact MvPolynomial.isWeightedHomogeneous_one (R := ℤ_[l]) (Formalism.GradedWeylDivisibility.colW 3 3)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro a b _
    simp
def scReads (ev : ℕ → ℤ) : Reads (scFrame l ev) (fun _ _ => 0) (dat ev) (plc l) where
  e0 := algebraMap ℚ (PadicAlgCl l)
  ix i := ((), (show Fin 3 from i) + 1)
  rd :=
    { toFun := fun f _ => algebraMap ℚ (PadicAlgCl l) (f.1 ()) • oneVec l 3
      map_add' := fun f g => funext fun _ => by
        change algebraMap ℚ (PadicAlgCl l) ((show ℚ from f.1 ()) + (show ℚ from g.1 ())) • oneVec l 3 = _
        rw [map_add, add_smul]; rfl
      map_smul' := fun c f => funext fun _ => by
        change algebraMap ℚ (PadicAlgCl l) (c * (show ℚ from f.1 ())) • oneVec l 3 = _
        rw [map_mul, mul_smul]; rfl }
  place x := Iff.rfl
  range x := by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [eq_intCast Rat.ringOfIntegersEquiv.symm n]
    exact ⟨(n : ℤ_[l]), (map_intCast (embZ l) n).trans (by simp)⟩
  form f := by
    refine ⟨fun _ _ _ => rfl, fun κ g => ?_⟩
    have e3 : (scFrame l ev).emb ((scFrame l ev).chi κ) = 1 := map_one (embZ l)
    rw [e3, one_smul]
    change grp (PadicAlgCl l) 3 (fun (_ : Unit) _ => 0) _ (algebraMap ℚ (PadicAlgCl l) (f.1 ()) • oneVec l 3) =
      algebraMap ℚ (PadicAlgCl l) (f.1 ()) • oneVec l 3
    rw [map_smul, grp_oneVec]
  indep n f hf := by
    have h1 : n ≤ 1 := by
      have := (hf.map' (Submodule.subtype _) (Submodule.ker_subtype _)).fintype_card_le_finrank
      have e : Module.finrank ℚ (Unit → ℚ) = 1 := by simp
      rw [Fintype.card_fin] at this
      exact this.trans e.le
    haveI : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 h1
    rw [linearIndependent_subsingleton_index_iff]
    intro a h0
    have h2 := congrArg (cc l) (congrFun h0 (1 : GL (Fin 3) ℤ_[l]))
    change cc l (algebraMap ℚ (PadicAlgCl l) ((f a).1 ()) • oneVec l 3) = cc l 0 at h2
    rw [map_smul, cc_one, smul_eq_mul, mul_one, map_zero] at h2
    have h3 := (map_eq_zero (algebraMap ℚ (PadicAlgCl l))).1 h2
    exact hf.ne_zero a (Subtype.ext (funext fun _ => h3))
  hecke i f g := by
    change algebraMap ℚ (PadicAlgCl l) ((ev ((show Fin 3 from i) + 1) : ℚ) * (show ℚ from f.1 ())) • oneVec l 3 =
      embZ l (ev ((show Fin 3 from i) + 1) : ℤ_[l]) • ∑ s ∈ ({1} : Finset (GL (Fin 3) ℤ_[l])), algebraMap ℚ (PadicAlgCl l) (f.1 ()) • oneVec l 3
    rw [Finset.sum_singleton, map_mul, mul_smul, map_intCast, map_intCast]
  nab f hf g := by
    have hf' : (show ℚ from f.1 ()) ∈ Submodule.span (𝓞 ℚ) {(1 : ℚ)} := hf ()
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf'
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective c
    rw [eq_intCast Rat.ringOfIntegersEquiv.symm n] at hc
    refine AddSubgroup.subset_closure ⟨(n : ℤ_[l]), fun _ => ⟨1, one_mem_dualWeyl l 3⟩, fun τ => ⟨_, one_mem_int l, map_one _⟩, ?_⟩
    change algebraMap ℚ (PadicAlgCl l) (f.1 ()) • oneVec l 3 = embZ l (n : ℤ_[l]) • oneVec l 3
    have : (show ℚ from f.1 ()) = (n : ℚ) := by
      have h2 : ((n : 𝓞 ℚ) • (1 : ℚ)) = (n : ℚ) := by rw [Int.cast_smul_eq_zsmul]; simp
      exact hc.symm.trans h2
    rw [map_intCast, ← map_intCast (algebraMap ℚ (PadicAlgCl l)), ← this]
  del f hf := by
    have hn : ∀ c : ℤ_[l], ‖embZ l c‖ ≤ 1 := fun c => by
      change ‖algebraMap ℚ_[l] (PadicAlgCl l) (c : ℚ_[l])‖ ≤ 1
      rw [norm_algebraMap']
      exact c.2
    have key : ∀ y ∈ (scFrame l ev).latD (fun _ _ => 0), ‖cc l y‖ ≤ 1 := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨c, x, hx, rfl⟩ := hy
        obtain ⟨x0, -, hx0⟩ := hx ()
        rw [map_smul, cc_tprod, smul_eq_mul, ← hx0, MvPolynomial.coeff_map, norm_mul]
        exact mul_le_one₀ (hn c) (norm_nonneg _) (hn _)
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      | neg a _ ha => rwa [map_neg, norm_neg]
    have h := key _ (hf (1 : GL (Fin 3) ℤ_[l]))
    set q : ℚ := f.1 () with hq
    change ‖cc l (algebraMap ℚ (PadicAlgCl l) q • oneVec l 3)‖ ≤ 1 at h
    rw [map_smul, cc_one, smul_eq_mul, mul_one] at h
    have e : ∀ a : ℚ, ‖algebraMap ℚ (PadicAlgCl l) a‖ = ‖(a : ℚ_[l])‖ := fun a => by
      rw [← norm_algebraMap' (PadicAlgCl l) (a : ℚ_[l])]; simp
    rw [e] at h
    refine ⟨((q.den : ℕ) : 𝓞 ℚ), ?_, fun c => ?_⟩
    · change ¬ ‖algebraMap ℚ (PadicAlgCl l) (((q.den : ℕ) : 𝓞 ℚ) : ℚ)‖ < 1
      rw [e]
      have := PadicInt.norm_natCast_eq_one_iff (p := l) (n := q.den)
      have hu := PadicInt.isUnit_den q h
      rw [PadicInt.isUnit_iff, PadicInt.norm_def] at hu
      simp only [map_natCast, Rat.cast_natCast]
      simp only [PadicInt.coe_natCast] at hu
      rw [hu]; exact lt_irrefl _
    · change ((q.den : ℕ) : 𝓞 ℚ) • q ∈ Submodule.span (𝓞 ℚ) {(1 : ℚ)}
      refine Submodule.mem_span_singleton.2 ⟨(q.num : 𝓞 ℚ), ?_⟩
      rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
      simp [mul_comm (q.den : ℚ), Rat.mul_den_eq_num]
def th (ev : ℕ → ℤ) : (scFrame l ev).I → PadicAlgCl l := fun i => (ev ((show Fin 3 from i) + 1) : PadicAlgCl l)
def evYes : ℕ → ℤ
  | 0 => 1
  | 1 => 7
  | 2 => 7
  | 3 => 1
  | _ => 0
def evNo : ℕ → ℤ
  | 0 => 1
  | 1 => 10
  | 2 => 8
  | 3 => 1
  | _ => 0
def allPlaces (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] : FrobNorm E Ω l (HeightOneSpectrum (𝓞 E)) where
  lab := id
  sgn := -1
  tw := 1
  cont := continuous_const
  cofin := by simp
end GlobalTheory.ExpFrame.Inhab
end


