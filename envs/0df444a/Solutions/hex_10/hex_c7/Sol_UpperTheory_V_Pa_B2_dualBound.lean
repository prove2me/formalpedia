-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.dualBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:37:11.850797+00:00
-- url     : https://prove2.me/submissions/1c99510b-7332-46c5-b74a-d4302d57a1bc

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_92.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_DualBound
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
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
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
section SlopeTestRemainingChoices
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {n a : ℕ}
private theorem ev_iff (Y : Matrix (Fin n) (Fin n) X) :
    Y ∈ Ev A X n a ↔ ∀ i j : Fin n, ¬ (((i : ℕ) < a) ↔ ((j : ℕ) < a)) → Y i j = 0 :=
  ⟨fun h i j e => (Submodule.mem_bot A).1 ((h i j).2 e),
    fun h i j => ⟨fun _ => Submodule.mem_top, fun e => (Submodule.mem_bot A).2 (h i j e)⟩⟩
private theorem ev_mul_od {E Y : Matrix (Fin n) (Fin n) X} (hE : E ∈ Ev A X n a) (hY : Y ∈ Od A X n a) :
    E * Y ∈ Od A X n a := by
  rw [od_iff] at hY ⊢
  rw [ev_iff] at hE
  intro i j e
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : ((i : ℕ) < a) ↔ ((k : ℕ) < a)
  · rw [hY k j (h.symm.trans e), mul_zero]
  · rw [hE i k h, zero_mul]
private theorem od_mul_ev {E Y : Matrix (Fin n) (Fin n) X} (hE : E ∈ Ev A X n a) (hY : Y ∈ Od A X n a) :
    Y * E ∈ Od A X n a := by
  rw [od_iff] at hY ⊢
  rw [ev_iff] at hE
  intro i j e
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : ((k : ℕ) < a) ↔ ((j : ℕ) < a)
  · rw [hY i k (e.trans h.symm), zero_mul]
  · rw [hE k j h, mul_zero]
private theorem ev_map {E : Matrix (Fin n) (Fin n) A} (hE : E ∈ Ev A A n a) :
    E.map (algebraMap A X) ∈ Ev A X n a := by
  rw [ev_iff] at hE ⊢
  intro i j h
  simp [Matrix.map_apply, hE i j h]
private theorem comm_span {M : Type} [AddCommGroup M] (φ : Od A X n a →+ M) (S : Set (Matrix (Fin n) (Fin n) A))
    (hS : ∀ E ∈ S, E ∈ Ev A A n a ∧ ∀ Y Y₁ Y₂ : Od A X n a,
      (Y₁ : Matrix (Fin n) (Fin n) X) = E.map (algebraMap A X) * Y →
      (Y₂ : Matrix (Fin n) (Fin n) X) = Y * E.map (algebraMap A X) → φ Y₁ = φ Y₂)
    (R : Matrix (Fin n) (Fin n) A) (hR : R ∈ Submodule.span A S) :
    R ∈ Ev A A n a ∧ ∀ Y Y₁ Y₂ : Od A X n a,
      (Y₁ : Matrix (Fin n) (Fin n) X) = R.map (algebraMap A X) * Y →
      (Y₂ : Matrix (Fin n) (Fin n) X) = Y * R.map (algebraMap A X) → φ Y₁ = φ Y₂ := by
  induction hR using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero =>
    refine ⟨Submodule.zero_mem _, fun Y Y₁ Y₂ h₁ h₂ => ?_⟩
    have e₁ : Y₁ = 0 := Subtype.ext (by rw [h₁]; simp)
    have e₂ : Y₂ = 0 := Subtype.ext (by rw [h₂]; simp)
    rw [e₁, e₂]
  | add x y _ _ hx hy =>
    refine ⟨Submodule.add_mem _ hx.1 hy.1, fun Y Y₁ Y₂ h₁ h₂ => ?_⟩
    let P : Od A X n a := ⟨x.map (algebraMap A X) * Y, ev_mul_od (ev_map hx.1) Y.2⟩
    let Q : Od A X n a := ⟨y.map (algebraMap A X) * Y, ev_mul_od (ev_map hy.1) Y.2⟩
    let P' : Od A X n a := ⟨Y * x.map (algebraMap A X), od_mul_ev (ev_map hx.1) Y.2⟩
    let Q' : Od A X n a := ⟨Y * y.map (algebraMap A X), od_mul_ev (ev_map hy.1) Y.2⟩
    have hmap : (x + y).map (algebraMap A X) = x.map (algebraMap A X) + y.map (algebraMap A X) := by
      ext i j
      simp
    have e₁ : Y₁ = P + Q := Subtype.ext (by rw [h₁, hmap, add_mul]; rfl)
    have e₂ : Y₂ = P' + Q' := Subtype.ext (by rw [h₂, hmap, mul_add]; rfl)
    rw [e₁, e₂, map_add, map_add, hx.2 Y P P' rfl rfl, hy.2 Y Q Q' rfl rfl]
  | smul c x _ hx =>
    refine ⟨Submodule.smul_mem _ c hx.1, fun Y Y₁ Y₂ h₁ h₂ => ?_⟩
    apply hx.2 (c • Y) Y₁ Y₂
    · rw [h₁]
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Submodule.coe_smul, smul_eq_mul,
        map_mul]
      simp only [Algebra.smul_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · rw [h₂]
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Submodule.coe_smul, smul_eq_mul,
        map_mul]
      simp only [Algebra.smul_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
private theorem first_raising_mem_equivariant : e1 X n a ∈ Ev A X n a := by
  rw [ev_iff]
  intro i j h
  have hij : i ≠ j := by
    rintro rfl
    exact h Iff.rfl
  simp [e1, Matrix.diagonal_apply_ne _ hij]
private theorem kill {M : Type} [AddCommGroup M] (φ : Od A X n a →+ M) (c : A)
    (h : ∀ Y Y₁ Y₂ : Od A X n a,
      (Y₁ : Matrix (Fin n) (Fin n) X) = (c • e1 A n a).map (algebraMap A X) * Y →
      (Y₂ : Matrix (Fin n) (Fin n) X) = Y * (c • e1 A n a).map (algebraMap A X) → φ Y₁ = φ Y₂)
    (Y : Od A X n a) : φ (c • Y) = 0 := by
  have hY := (od_iff (Y : Matrix (Fin n) (Fin n) X)).1 Y.2
  let U : Od A X n a := ⟨e1 X n a * Y, ev_mul_od (first_raising_mem_equivariant (A := A)) Y.2⟩
  let W : Od A X n a := ⟨Y * e1 X n a, od_mul_ev (first_raising_mem_equivariant (A := A)) Y.2⟩
  let dc : Matrix (Fin n) (Fin n) X := diagonal fun i : Fin n => if (i : ℕ) < a then algebraMap A X c else 0
  have hm : (c • e1 A n a).map (algebraMap A X) = dc := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : (i : ℕ) < a <;> simp [dc, e1, hi]
    · simp [dc, e1, Matrix.diagonal_apply_ne _ hij]
  have hdec : Y = U + W := by
    apply Subtype.ext
    ext i j
    show Y.1 i j = (e1 X n a * Y.1) i j + (Y.1 * e1 X n a) i j
    rw [e1, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : (i : ℕ) < a <;> by_cases hj : (j : ℕ) < a
    · simp [hi, hj, hY i j (iff_of_true hi hj)]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj, hY i j (iff_of_false hi hj)]
  have hU : φ (c • U) = 0 := by
    have := h U (c • U) 0 ?_ ?_
    · rw [this, map_zero]
    · rw [hm]
      ext i j
      show c • (e1 X n a * Y.1) i j = (dc * (e1 X n a * Y.1)) i j
      rw [Matrix.diagonal_mul, e1, Matrix.diagonal_mul]
      by_cases hi : (i : ℕ) < a <;> simp [hi, Algebra.smul_def]
    · rw [hm]
      ext i j
      show (0 : X) = (e1 X n a * Y.1 * dc) i j
      rw [Matrix.mul_diagonal, e1, Matrix.diagonal_mul]
      by_cases hi : (i : ℕ) < a <;> by_cases hj : (j : ℕ) < a
      · simp [hi, hj, hY i j (iff_of_true hi hj)]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
  have hW : φ (c • W) = 0 := by
    have := h W 0 (c • W) ?_ ?_
    · rw [← this, map_zero]
    · rw [hm]
      ext i j
      show (0 : X) = (dc * (Y.1 * e1 X n a)) i j
      rw [Matrix.diagonal_mul, e1, Matrix.mul_diagonal]
      by_cases hi : (i : ℕ) < a <;> by_cases hj : (j : ℕ) < a
      · simp [hi, hj, hY i j (iff_of_true hi hj)]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    · rw [hm]
      ext i j
      show c • (Y.1 * e1 X n a) i j = (Y.1 * e1 X n a * dc) i j
      rw [Matrix.mul_diagonal, e1, Matrix.mul_diagonal]
      by_cases hj : (j : ℕ) < a <;> simp [hj, Algebra.smul_def, mul_comm]
  rw [hdec, smul_add, map_add, hU, hW, add_zero]
private theorem pol_spec {K : Type} [Field K] (s : ℕ) (b : PowerSeries K) :
    ∃ (c : Fin s → K) (d : PowerSeries K), b = pol c + PowerSeries.X ^ s * d := by
  refine ⟨fun k => PowerSeries.coeff (k : ℕ) b, PowerSeries.mk fun k => PowerSeries.coeff (k + s) b, ?_⟩
  ext k
  rw [map_add, PowerSeries.coeff_X_pow_mul', pol, PowerSeries.coeff_mk]
  by_cases hk : k < s
  · simp [hk, Nat.not_le.mpr hk]
  · have hle : s ≤ k := Nat.le_of_not_lt hk
    simp [hk, hle, PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
private theorem od_dec {K : Type} [Field K] {X : Type} [CommRing X] [Algebra (PowerSeries K) X]
    (hX : Function.Surjective (algebraMap (PowerSeries K) X)) (s : ℕ) (Y : Od (PowerSeries K) X n a) :
    ∃ (c : Fin n → Fin n → Fin s → K) (Y' : Od (PowerSeries K) X n a),
      Y = odOf a (fun i j => pol (c i j)) + (PowerSeries.X : PowerSeries K) ^ s • Y' := by
  choose b hb using fun i j => hX ((Y : Matrix (Fin n) (Fin n) X) i j)
  choose c d hcd using fun i j => pol_spec (K := K) s (b i j)
  refine ⟨c, odOf (A := PowerSeries K) (X := X) a d, ?_⟩
  apply Subtype.ext
  ext i j
  simp only [odOf, Submodule.coe_add, Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
  by_cases hij : ((i : ℕ) < a ↔ (j : ℕ) < a)
  · simp [hij, (od_iff _).1 Y.2 i j hij]
  · simp only [hij, if_false]
    rw [← hb i j, hcd i j, map_add, Algebra.smul_def, map_mul]
end SlopeTestRemainingChoices
private theorem card_zmod_nsmul_eq_zero_le (l : ℕ) [Fact l.Prime] (N : ℕ) (hN : 0 < N) :
    Nat.card {y : ZMod l // N • y = 0} ≤ N := by
  by_cases hd : (N : ZMod l) = 0
  · have hdvd : l ∣ N := (ZMod.natCast_eq_zero_iff N l).mp hd
    calc Nat.card {y : ZMod l // N • y = 0} ≤ Nat.card (ZMod l) := Finite.card_subtype_le _
      _ = l := Nat.card_zmod l
      _ ≤ N := Nat.le_of_dvd hN hdvd
  · have hsub : Subsingleton {y : ZMod l // N • y = 0} := by
      constructor
      rintro ⟨y, hy⟩ ⟨z, hz⟩
      rw [nsmul_eq_mul] at hy hz
      have hy0 := (mul_eq_zero.mp hy).resolve_left hd
      have hz0 := (mul_eq_zero.mp hz).resolve_left hd
      exact Subtype.ext (hy0.trans hz0.symm)
    exact (Finite.card_le_one_iff_subsingleton.mpr hsub).trans hN
private theorem f_symm_eq_of_left_right_mul_mat {l : ℕ} [Fact l.Prime] {L : Loc} {G G0 : Glob l L} (hom : G.Hom G0) {n : ℕ}
    (x : NP G0.frame n) (e : ℕ) (D : Dat x.A (plOf G)) (hD : IsOd hom x (x.Am e) D)
    (f : D.M.X →+ ZMod l)
    (hf : ∀ g m, f (D.M.ρ g m) = PadicInt.toZMod ((G.ε g : ℤ_[l]ˣ) : ℤ_[l]) * f m)
    (g' : G0.frame.G₀) (hg' : g' ∈ G0.frame.G') (Y Y₁ Y₂ : Od x.A (x.Am e) n x.a)
    (h₁ : (Y₁ : Matrix (Fin n) (Fin n) (x.Am e)) = (mat x.ρ g').map (algebraMap x.A (x.Am e)) * Y)
    (h₂ : (Y₂ : Matrix (Fin n) (Fin n) (x.Am e)) = Y * (mat x.ρ g').map (algebraMap x.A (x.Am e))) :
    f (hD.e.symm Y₁) = f (hD.e.symm Y₂) := by
  obtain ⟨γ, hγ⟩ := hom.surj (g' : G0.Γ)
  have hγk : γ ∈ G.η.ker := by
    rw [MonoidHom.mem_ker, ← hom.η, hγ]
    exact g'.2
  let g : G.G₀ := ⟨γ, hγk⟩
  have hpg : hom.p₀ g = g' := Subtype.ext hγ
  have hε : G.ε γ = 1 := by
    rw [← hom.ε, hγ]
    exact hg'
  have hinv : (mat x.ρ g').map (algebraMap x.A (x.Am e)) * x.ρX (x.Am e) g'⁻¹ = 1 := by
    simp only [NP.ρX]
    rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hρ : x.ρX (x.Am e) g' = (mat x.ρ g').map (algebraMap x.A (x.Am e)) := rfl
  have hf' := hf γ (hD.e.symm Y₂)
  rw [hε] at hf'
  simp only [Units.val_one, map_one, one_mul] at hf'
  have hY : hD.e.symm Y₁ = D.M.ρ γ (hD.e.symm Y₂) := by
    apply hD.e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    have := hD.act g (hD.e.symm Y₂)
    rw [this, LinearEquiv.apply_symm_apply, map_inv, hpg, h₁, h₂, hρ, mul_assoc, mul_assoc, hinv, mul_one]
  rw [hY, hf']
end

set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
set_option maxHeartbeats 800000
namespace UpperTheory.V.Pa.B2
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (x : NP G0.frame n), ∃ C : ℕ, ∀ (G : Glob l L) (h : G.Hom G0) (e : ℕ) (D : Dat x.A (plOf G)), IsOd h x (x.Am e) D → Nat.card {f : D.M.X →+ ZMod l // ∀ g m, f (D.M.ρ g m) = PadicInt.toZMod ((G.ε g : ℤ_[l]ˣ) : ℤ_[l]) * f m} ≤ Nat.card x.K ^ C := by
  intro l _ L G0 n x
  obtain ⟨s, hs⟩ := x.span (e1 x.A n x.a) first_raising_mem_equivariant
  refine ⟨Nat.card x.K * (n * n * s), ?_⟩
  intro G hom e D hD
  let Ψ : (Fin n × Fin n × Fin s → x.K) →+ Od x.A (x.Am e) n x.a :=
    { toFun := fun c => odOf x.a (fun i j => pol (fun k => c (i, j, k)))
      map_zero' := by
        apply Subtype.ext
        ext i j
        simp only [odOf, Matrix.of_apply, Submodule.coe_zero, Matrix.zero_apply]
        split_ifs
        · rfl
        · have : pol (s := s) (fun _ => (0 : x.K)) = 0 := by
            ext k
            simp [pol, PowerSeries.coeff_mk]
          exact (congrArg (algebraMap x.A (x.Am e)) this).trans (map_zero _)
      map_add' := fun c c' => by
        apply Subtype.ext
        ext i j
        simp only [odOf, Matrix.of_apply, Submodule.coe_add, Matrix.add_apply]
        split_ifs
        · simp
        · have : pol (fun k => (c + c') (i, j, k)) = pol (fun k => c (i, j, k)) + pol (fun k => c' (i, j, k)) := by
            ext k
            simp only [pol, PowerSeries.coeff_mk, map_add, Pi.add_apply]
            split_ifs <;> simp
          rw [this, map_add] }
  have hkill : ∀ f : {f : D.M.X →+ ZMod l // ∀ g m, f (D.M.ρ g m) = PadicInt.toZMod ((G.ε g : ℤ_[l]ˣ) : ℤ_[l]) * f m},
      ∀ Y : Od x.A (x.Am e) n x.a, f.1 (hD.e.symm ((PowerSeries.X : x.A) ^ s • Y)) = 0 := by
    intro f Y
    let φ : Od x.A (x.Am e) n x.a →+ ZMod l := f.1.comp hD.e.symm.toLinearMap.toAddMonoidHom
    have hS : ∀ E ∈ mat x.ρ '' (G0.frame.G' : Set G0.frame.G₀), E ∈ Ev x.A x.A n x.a ∧
        ∀ Y Y₁ Y₂ : Od x.A (x.Am e) n x.a,
          (Y₁ : Matrix (Fin n) (Fin n) (x.Am e)) = E.map (algebraMap x.A (x.Am e)) * Y →
          (Y₂ : Matrix (Fin n) (Fin n) (x.Am e)) = Y * E.map (algebraMap x.A (x.Am e)) → φ Y₁ = φ Y₂ := by
      rintro E ⟨g', hg', rfl⟩
      exact ⟨x.blk g', fun Y Y₁ Y₂ h₁ h₂ => f_symm_eq_of_left_right_mul_mat hom x e D hD f.1 f.2 g' hg' Y Y₁ Y₂ h₁ h₂⟩
    have hcs := comm_span (A := x.A) (X := x.Am e) φ _ hS _ hs
    exact kill φ (PowerSeries.X ^ s) hcs.2 Y
  have hK : 0 < Nat.card x.K := Nat.card_pos
  have hsmul0 : ∀ v : (Fin n × Fin n × Fin s → x.K), Nat.card x.K • v = 0 := by
    intro v
    ext t
    simp only [Pi.smul_apply, Pi.zero_apply]
    exact card_nsmul_eq_zero'
  let Φ : {f : D.M.X →+ ZMod l // ∀ g m, f (D.M.ρ g m) = PadicInt.toZMod ((G.ε g : ℤ_[l]ˣ) : ℤ_[l]) * f m} →
      (Fin n × Fin n × Fin s → x.K → {y : ZMod l // Nat.card x.K • y = 0}) :=
    fun f t v => ⟨f.1 (hD.e.symm (Ψ (Pi.single t v))), by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hsmul0, map_zero, map_zero, map_zero]⟩
  have hinj : Function.Injective Φ := by
    intro f f' hff
    apply Subtype.ext
    ext m
    obtain ⟨c, Y', hY⟩ := od_dec (K := x.K) (X := x.Am e) (n := n) (a := x.a)
      (fun y => Ideal.Quotient.mk_surjective y) s (hD.e m)
    have key : ∀ f : {f : D.M.X →+ ZMod l // ∀ g m, f (D.M.ρ g m) = PadicInt.toZMod ((G.ε g : ℤ_[l]ˣ) : ℤ_[l]) * f m},
        f.1 m = ∑ t, (Φ f t (c t.1 t.2.1 t.2.2)).1 := by
      intro f
      have hm : m = hD.e.symm (Ψ (fun t => c t.1 t.2.1 t.2.2))
          + hD.e.symm ((PowerSeries.X : x.A) ^ s • Y') := by
        rw [← map_add]
        apply hD.e.injective
        rw [LinearEquiv.apply_symm_apply, hY]
        rfl
      conv_lhs => rw [hm]
      have hsum : (fun t => c t.1 t.2.1 t.2.2 : Fin n × Fin n × Fin s → x.K)
          = ∑ t, Pi.single t (c t.1 t.2.1 t.2.2) := (Finset.univ_sum_single _).symm
      rw [map_add, hkill f Y', add_zero, hsum, map_sum, map_sum, map_sum]
    rw [key f, key f', hff]
  calc _ ≤ Nat.card (Fin n × Fin n × Fin s → x.K → {y : ZMod l // Nat.card x.K • y = 0}) :=
        Nat.card_le_card_of_injective Φ hinj
    _ = (Nat.card {y : ZMod l // Nat.card x.K • y = 0} ^ Nat.card x.K) ^ (n * n * s) := by
        rw [Nat.card_fun, Nat.card_fun]
        simp [Nat.card_prod, mul_assoc]
    _ ≤ (Nat.card x.K ^ Nat.card x.K) ^ (n * n * s) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (card_zmod_nsmul_eq_zero_le l _ hK) _) _
    _ = Nat.card x.K ^ (Nat.card x.K * (n * n * s)) := by rw [← pow_mul]
end UpperTheory.V.Pa.B2
