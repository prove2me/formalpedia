-- Prove2me | solution 1 for UpperTheory.V.Pa.gwBare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:32:54.908378+00:00
-- url     : https://prove2.me/submissions/ded0a47f-6d04-4f47-bb06-e49ab258d776

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_65.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_GwBare
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_ca.hex_03.Thm_GlobalTheory_Cyc_TwistLift_contAction_charRep
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6e.hex_75.Thm_GlobalTheory_DualSide_contAction_twDual
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_DualSide_finite_TDual
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_f5.hex_70.Thm_GlobalTheory_Published_PoitouTate_contAction_charRep
import Theorems.hex_2a.hex_a3.Thm_GlobalTheory_Published_PoitouTate_exists_lift_cycMod
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_Published_TameSymbol_of_equiv
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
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
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd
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
import Theorems.hex_f3.hex_4d.Thm_ReciprocityTheory_Gal_coboundaries_le_cocycles
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel
import Theorems.hex_b5.hex_be.Thm_ReciprocityTheory_Gal_mem_perpCond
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_63.hex_fe.Thm_UpperTheory_V_Af_BlochKatoSelmerVanishes_of_surjective
import Theorems.hex_8c.hex_c7.Thm_UpperTheory_V_Af_IsAdOf_of_surjective
import Theorems.hex_ea.hex_ae.Thm_UpperTheory_V_Af_IsBK_of_surjective
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_44.hex_ac.Thm_UpperTheory_V_Pa_mem_Bl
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
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
noncomputable section
section Count
variable {k G M : Type} [CommRing k] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k G M)
private theorem card_cls (h : ContAction ρ) (L : Submodule k (H1 ρ)) :
    (cls ρ L).ncard = Nat.card (B1 ρ) * Nat.card L := by
  have e1 : cls ρ L = Subtype.val '' ((fun z : Z1 ρ => (Submodule.Quotient.mk z : H1 ρ)) ⁻¹' (L : Set (H1 ρ))) := by
    ext z
    constructor
    · rintro ⟨hz, h⟩; exact ⟨⟨z, hz⟩, h, rfl⟩
    · rintro ⟨z, h, rfl⟩; exact ⟨z.2, h⟩
  have e2 := (Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet
    ((B1 ρ).comap (Z1 ρ).subtype).toAddSubgroup (L : Set (H1 ρ)))).trans (Nat.card_prod _ _)
  have e3 : Nat.card ((B1 ρ).comap (Z1 ρ).subtype) = Nat.card (B1 ρ) :=
    Nat.card_congr (Submodule.comapSubtypeEquivOfLe (coboundaries_le_cocycles ρ h)).toEquiv
  rw [e1, Set.ncard_image_of_injective _ Subtype.val_injective, ← e3]
  exact e2
omit [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M] in
private theorem card_coboundaries_mul_card_h0 : Nat.card (B1 ρ) * Nat.card (H0 ρ) = Nat.card M := by
  have e : LinearMap.ker (d0 ρ) = H0 ρ := by
    ext m
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun g => sub_eq_zero
  rw [← e, Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (d0 ρ)), mul_comm]
  congr 1
  exact (Nat.card_congr (d0 ρ).quotKerEquivRange.toEquiv).symm
private theorem Zl_iff (z : G → M) : z ∈ Zl ρ ↔ z ∈ Z1 ρ :=
  and_congr_left' (IsLocallyConstant.iff_continuous z)
private theorem fin_Zl [Finite M] [Finite (H1 ρ)] : Finite (Zl ρ) := by
  have : Finite (B1 ρ) := Finite.of_surjective _ (d0 ρ).surjective_rangeRestrict
  have : Finite ((B1 ρ).comap (Z1 ρ).subtype) :=
    Finite.of_injective (fun x => (⟨x.1.1, x.2⟩ : B1 ρ)) fun x y h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  have : Finite (Z1 ρ) := Finite.of_equiv (H1 ρ × (B1 ρ).comap (Z1 ρ).subtype)
    (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := ((B1 ρ).comap (Z1 ρ).subtype).toAddSubgroup)).symm
  exact Finite.of_injective (fun x => (⟨x.1, (Zl_iff ρ _).1 x.2⟩ : Z1 ρ)) fun x y h => Subtype.ext (Subtype.mk.inj h)
end Count
private theorem ex_cls {n : ℕ} {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [Module (ZMod n) M]
    [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation (ZMod n) G M) (N : AddSubgroup (G → M))
    (h1 : (Bl ρ).toAddSubgroup ≤ N) (h2 : N ≤ (Zl ρ).toAddSubgroup) :
    ∃ L : Submodule (ZMod n) (H1 ρ), cls ρ L = N := by
  refine ⟨((AddSubgroup.toZModSubmodule n N).comap (Z1 ρ).subtype).map (Submodule.mkQ _), ?_⟩
  ext z
  constructor
  · rintro ⟨hz, y, hy, e⟩
    have e' : y.1 - z ∈ B1 ρ := (Submodule.Quotient.eq ((B1 ρ).comap (Z1 ρ).subtype)).1 e
    have := N.sub_mem hy (h1 e')
    simpa using this
  · intro hz
    exact ⟨(Zl_iff ρ z).1 (h2 hz), ⟨z, _⟩, hz, rfl⟩
private theorem conc_core {n : ℕ} {Γ M M' W : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module (ZMod n) M]
    [AddCommGroup M'] [Module (ZMod n) M'] [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace M'] [DiscreteTopology M']
    [Finite M] [Finite M'] [Fintype W] {D : W → Type} [∀ w, Group (D w)] [∀ w, TopologicalSpace (D w)]
    (ρ : Representation (ZMod n) Γ M) (ρ' : Representation (ZMod n) Γ M') (ι : ∀ w, D w →* Γ) (hι : ∀ w, Continuous (ι w))
    (a : ℕ) (h : ContAction ρ) (h' : ContAction ρ') [Finite (H1 ρ)] [Finite (H1 ρ')]
    (P : LocCond ρ ι → LocCond ρ' ι) (hP : ∀ L w, L w = ⊤ → ∀ y ∈ P L w, y = 0)
    (gw : ∀ L, Nat.card (Sel ρ ι hι L) * (∏ w, Nat.card (H0 (ρ.comp (ι w)))) * a ≤
      Nat.card (Sel ρ' ι hι (P L)) * Nat.card (H0 ρ) * ∏ w, Nat.card (L w)) : Conc ρ ρ' ι a := by
  intro 𝓛 h𝓛
  have f' := fin_Zl ρ'
  refine ⟨fin_Zl ρ, f', ?_⟩
  choose L hL using fun w => ex_cls (ρ.comp (ι w)) (𝓛 w) (h𝓛 w).1 (h𝓛 w).2
  have e1 : {z | z ∈ Zl ρ ∧ ∀ w, z ∘ ι w ∈ 𝓛 w} = cls ρ (Sel ρ ι hι L) := by
    ext z
    constructor
    · rintro ⟨hz, hw⟩
      refine ⟨(Zl_iff ρ z).1 hz, (mem_Sel _ _ _ _ _).2 fun w => ?_⟩
      have : z ∘ ι w ∈ cls (ρ.comp (ι w)) (L w) := by rw [hL]; exact hw w
      exact this.2
    · rintro ⟨hz, hw⟩
      refine ⟨(Zl_iff ρ z).2 hz, fun w => ?_⟩
      have : z ∘ ι w ∈ cls (ρ.comp (ι w)) (L w) := ⟨(restrictCocycles1 ρ (ι w) (hι w) ⟨z, hz⟩).2, (mem_Sel _ _ _ _ _).1 hw w⟩
      rwa [hL] at this
  have e2 : cls ρ' (Sel ρ' ι hι (P L)) ⊆ {y | y ∈ Zl ρ' ∧ ∀ w,
      𝓛 w = (Zl (ρ.comp (ι w) : Representation (ZMod n) (D w) M)).toAddSubgroup →
        y ∘ ι w ∈ Bl (ρ'.comp (ι w) : Representation (ZMod n) (D w) M')} := by
    rintro y ⟨hy, hw⟩
    refine ⟨(Zl_iff ρ' y).2 hy, fun w e => ?_⟩
    have ht : L w = ⊤ := eq_top_iff.2 fun x _ => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      have : x.1 ∈ cls (ρ.comp (ι w)) (L w) := by rw [hL, e]; exact (Zl_iff _ _).2 x.2
      exact this.2
    have h0 := hP L w ht _ ((mem_Sel _ _ _ _ _).1 hw w)
    exact (Submodule.Quotient.mk_eq_zero ((B1 (ρ'.comp (ι w))).comap (Z1 (ρ'.comp (ι w))).subtype)).1 h0
  have e3 := Set.ncard_le_ncard e2 ((Set.toFinite (Zl ρ' : Set (Γ → M'))).subset fun y hy => hy.1)
  have e4 : ∀ w, Nat.card (𝓛 w) = Nat.card (B1 (ρ.comp (ι w))) * Nat.card (L w) := fun w => by
    rw [← card_cls _ (h.comp' (hι w)), hL]; rfl
  have e5 : Nat.card M ^ Fintype.card W =
      (∏ w, Nat.card (B1 (ρ.comp (ι w)))) * ∏ w, Nat.card (H0 (ρ.comp (ι w))) := by
    rw [← Finset.prod_mul_distrib]
    simp only [card_coboundaries_mul_card_h0, Finset.prod_const, Finset.card_univ]
  rw [card_cls _ h'] at e3
  rw [e1, card_cls _ h, e5]
  simp only [e4, Finset.prod_mul_distrib]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e3))
  have e6 := Nat.mul_le_mul_left (Nat.card (B1 ρ) * Nat.card (B1 ρ') * ∏ w, Nat.card (B1 (ρ.comp (ι w)))) (gw L)
  rw [← card_coboundaries_mul_card_h0 ρ]
  change _ * _ * Nat.card (B1 ρ') * _ * _ ≤ _
  convert e6 using 1 <;> ring
section Transport
variable {R₁ R₂ G₁ G₂ M₁ M₂ : Type} [CommRing R₁] [CommRing R₂] [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
variable {ρ₁ : Representation R₁ G₁ M₁} {ρ₂ : Representation R₂ G₂ M₂} {e : G₁ ≃ₜ* G₂} {β : M₁ ≃+ M₂}
private theorem transport_cocycle_mem (h : ∀ g m, β (ρ₁ g m) = ρ₂ (e g) (β m)) {z : G₁ → M₁} (hz : z ∈ Zl ρ₁) : tr e β z ∈ Zl ρ₂ := by
  refine ⟨(hz.1.comp β).comp_continuous e.symm.continuous, fun g g' => ?_⟩
  change β (z (e.symm (g * g'))) = β (z (e.symm g)) + ρ₂ g (β (z (e.symm g')))
  rw [map_mul, hz.2, map_add, h, e.apply_symm_apply]
private theorem transport_coboundary_mem (h : ∀ g m, β (ρ₁ g m) = ρ₂ (e g) (β m)) {z : G₁ → M₁} (hz : z ∈ Bl ρ₁) : tr e β z ∈ Bl ρ₂ := by
  obtain ⟨m, hm⟩ := (mem_Bl _).1 hz
  refine (mem_Bl _).2 ⟨β m, fun g => ?_⟩
  change β (z (e.symm g)) = _
  rw [hm, map_sub, h, e.apply_symm_apply]
private theorem tr_sym (h : ∀ g m, β (ρ₁ g m) = ρ₂ (e g) (β m)) (g : G₂) (m : M₂) :
    β.symm (ρ₂ g m) = ρ₁ (e.symm g) (β.symm m) := by
  rw [β.symm_apply_eq, h, e.apply_symm_apply, β.apply_symm_apply]
private theorem tr_Zl (h : ∀ g m, β (ρ₁ g m) = ρ₂ (e g) (β m)) (z : G₁ → M₁) : tr e β z ∈ Zl ρ₂ ↔ z ∈ Zl ρ₁ :=
  ⟨fun hz => by
    have := transport_cocycle_mem (tr_sym h) hz
    rwa [show tr e.symm β.symm (tr e β z) = z from (tr e β).symm_apply_apply z] at this, transport_cocycle_mem h⟩
private theorem tr_Bl (h : ∀ g m, β (ρ₁ g m) = ρ₂ (e g) (β m)) (z : G₁ → M₁) : tr e β z ∈ Bl ρ₂ ↔ z ∈ Bl ρ₁ :=
  ⟨fun hz => by
    have := transport_coboundary_mem (tr_sym h) hz
    rwa [show tr e.symm β.symm (tr e β z) = z from (tr e β).symm_apply_apply z] at this, transport_coboundary_mem h⟩
end Transport
private theorem conc_congr {R₁ R₁' Γ₁ M₁' W₁ R₂ R₂' Γ₂ M₂' W₂ M : Type} [AddCommGroup M]
    [CommRing R₁] [CommRing R₁'] [Group Γ₁] [TopologicalSpace Γ₁] [Module R₁ M]
    [AddCommGroup M₁'] [Module R₁' M₁'] [Fintype W₁] {D₁ : W₁ → Type} [∀ w, Group (D₁ w)] [∀ w, TopologicalSpace (D₁ w)]
    [CommRing R₂] [CommRing R₂'] [Group Γ₂] [TopologicalSpace Γ₂] [Module R₂ M]
    [AddCommGroup M₂'] [Module R₂' M₂'] [Fintype W₂] {D₂ : W₂ → Type} [∀ w, Group (D₂ w)] [∀ w, TopologicalSpace (D₂ w)]
    (ρ₁ : Representation R₁ Γ₁ M) (ρ₁' : Representation R₁' Γ₁ M₁') (ι₁ : ∀ w, D₁ w →* Γ₁)
    (ρ₂ : Representation R₂ Γ₂ M) (ρ₂' : Representation R₂' Γ₂ M₂') (ι₂ : ∀ w, D₂ w →* Γ₂) (a : ℕ)
    (e : Γ₁ ≃ₜ* Γ₂) (β : M₁' ≃+ M₂') (σ : W₁ ≃ W₂) (α : ∀ w, D₂ (σ w) ≃ₜ* D₁ w)
    (h : ∀ g m, ρ₁ g m = ρ₂ (e g) m) (h' : ∀ g m, β (ρ₁' g m) = ρ₂' (e g) (β m))
    (hι : ∀ w g, ι₂ (σ w) g = e (ι₁ w (α w g))) (H : Conc ρ₁ ρ₁' ι₁ a) : Conc ρ₂ ρ₂' ι₂ a := by
  intro 𝓛 h𝓛
  let i := AddEquiv.refl M
  have hi : ∀ g m, i (ρ₁ g m) = ρ₂ (e g) (i m) := h
  have l1 : ∀ w g m, i ((ρ₁.comp (ι₁ w) : Representation R₁ (D₁ w) M) g m) =
      (ρ₂.comp (ι₂ (σ w)) : Representation R₂ (D₂ (σ w)) M) ((α w).symm g) (i m) := fun w g m => by
    simp only [MonoidHom.comp_apply, hι, ContinuousMulEquiv.apply_symm_apply]; exact h _ _
  have l2 : ∀ w g m, β ((ρ₁'.comp (ι₁ w) : Representation R₁' (D₁ w) M₁') g m) =
      (ρ₂'.comp (ι₂ (σ w)) : Representation R₂' (D₂ (σ w)) M₂') ((α w).symm g) (β m) := fun w g m => by
    simp only [MonoidHom.comp_apply, hι, ContinuousMulEquiv.apply_symm_apply]; exact h' _ _
  have c1 : ∀ w (z : Γ₁ → M), tr e i z ∘ ι₂ (σ w) = tr (α w).symm i (z ∘ ι₁ w) := fun w z => by
    funext g
    change i (z (e.symm (ι₂ (σ w) g))) = i (z (ι₁ w (α w g)))
    rw [hι, e.symm_apply_apply]
  have c2 : ∀ w (z : Γ₁ → M₁'), tr e β z ∘ ι₂ (σ w) = tr (α w).symm β (z ∘ ι₁ w) := fun w z => by
    funext g
    change β (z (e.symm (ι₂ (σ w) g))) = β (z (ι₁ w (α w g)))
    rw [hι, e.symm_apply_apply]
  let 𝓚 : ∀ w, AddSubgroup (D₁ w → M) := fun w => (𝓛 (σ w)).comap (tr (α w).symm i).toAddMonoidHom
  have hK : ∀ w z, z ∈ 𝓚 w ↔ tr (α w).symm i z ∈ 𝓛 (σ w) := fun _ _ => Iff.rfl
  obtain ⟨f1, f2, H⟩ := H 𝓚 fun w =>
    ⟨fun z hz => (h𝓛 _).1 ((tr_Bl (l1 w) z).2 hz), fun z hz => (tr_Zl (l1 w) z).1 ((h𝓛 _).2 hz)⟩
  refine ⟨Finite.of_equiv _ ((tr e i).toEquiv.subtypeEquiv fun z => (tr_Zl hi z).symm),
    Finite.of_equiv _ ((tr e β).toEquiv.subtypeEquiv fun z => (tr_Zl h' z).symm), ?_⟩
  have e1 : {z | z ∈ Zl ρ₁ ∧ ∀ w, z ∘ ι₁ w ∈ 𝓚 w}.ncard = {z | z ∈ Zl ρ₂ ∧ ∀ w, z ∘ ι₂ w ∈ 𝓛 w}.ncard := by
    refine Set.ncard_congr (fun z _ => tr e i z) ?_ (fun _ _ _ _ h => (tr e i).injective h) ?_
    · rintro z ⟨hz, hw⟩
      refine ⟨(tr_Zl hi z).2 hz, σ.surjective.forall.2 fun w => ?_⟩
      rw [c1]; exact hw w
    · intro z hz
      obtain ⟨z, rfl⟩ := (tr e i).surjective z
      refine ⟨z, ⟨(tr_Zl hi z).1 hz.1, fun w => ?_⟩, rfl⟩
      rw [hK, ← c1]; exact hz.2 _
  have e2 : Nat.card (Bl ρ₁') = Nat.card (Bl ρ₂') :=
    Nat.card_congr ((tr e β).toEquiv.subtypeEquiv fun z => (tr_Bl h' z).symm)
  have e3 : ∏ w, Nat.card (𝓚 w) = ∏ w, Nat.card (𝓛 w) :=
    Fintype.prod_equiv σ _ _ fun w => Nat.card_congr ((tr (α w).symm i).toEquiv.subtypeEquiv (hK w))
  have e4 : ∀ w, 𝓚 w = (Zl (ρ₁.comp (ι₁ w) : Representation R₁ (D₁ w) M)).toAddSubgroup ↔
      𝓛 (σ w) = (Zl (ρ₂.comp (ι₂ (σ w)) : Representation R₂ (D₂ (σ w)) M)).toAddSubgroup := fun w => by
    simp only [AddSubgroup.ext_iff, Submodule.mem_toAddSubgroup]
    rw [(tr (α w).symm i).surjective.forall]
    exact forall_congr' fun z => by rw [hK, tr_Zl (l1 w)]
  have e5 : {y | y ∈ Zl ρ₁' ∧ ∀ w, 𝓚 w = (Zl (ρ₁.comp (ι₁ w) : Representation R₁ (D₁ w) M)).toAddSubgroup →
        y ∘ ι₁ w ∈ Bl (ρ₁'.comp (ι₁ w) : Representation R₁' (D₁ w) M₁')}.ncard =
      {y | y ∈ Zl ρ₂' ∧ ∀ w, 𝓛 w = (Zl (ρ₂.comp (ι₂ w) : Representation R₂ (D₂ w) M)).toAddSubgroup →
        y ∘ ι₂ w ∈ Bl (ρ₂'.comp (ι₂ w) : Representation R₂' (D₂ w) M₂')}.ncard := by
    refine Set.ncard_congr (fun z _ => tr e β z) ?_ (fun _ _ _ _ h => (tr e β).injective h) ?_
    · rintro z ⟨hz, hw⟩
      refine ⟨(tr_Zl h' z).2 hz, σ.surjective.forall.2 fun w hL => ?_⟩
      rw [c2, tr_Bl (l2 w)]; exact hw w ((e4 w).2 hL)
    · intro z hz
      obtain ⟨z, rfl⟩ := (tr e β).surjective z
      refine ⟨z, ⟨(tr_Zl h' z).1 hz.1, fun w hL => ?_⟩, rfl⟩
      rw [← tr_Bl (l2 w), ← c2]; exact hz.2 _ ((e4 w).1 hL)
  rwa [e1, e2, e3, e5, Fintype.card_congr σ] at H
private theorem cup_inj {R Γ D M : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    [Group Γ] [Group D] [TopologicalSpace D] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [DiscreteTopology M] (χ : Γ →* Rˣ) (ρ : Representation R Γ M) (φ : D →* Γ)
    (hρ : ContAction (ρ.comp φ)) (χ' : D →* Rˣ) (e : χ' = χ.comp φ)
    (h : Function.Injective (cupH1H1TwistedDual χ' (ρ.comp φ) (MonoidHom.id D) (hρ.comp' continuous_id))) :
    Function.Injective (cupH1H1TwistedDual χ ρ φ hρ) := by
  subst e
  have e1 : (twDual χ ρ).comp φ = (twDual (χ.comp φ) (ρ.comp φ)).comp (MonoidHom.id D) := by
    refine MonoidHom.ext fun g => LinearMap.ext fun y => TDual.ext fun m => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, twDual_apply, map_inv φ]
  have gen : ∀ (σ σ' : Representation R D (TDual R M)) (_ : σ = σ') h1 h2,
      Function.Injective (cupProductH1H1 σ' (ρ.comp φ) ((charRep χ).comp φ) evalPair.flip
        continuous_of_discreteTopology h2 hρ) →
      Function.Injective (cupProductH1H1 σ (ρ.comp φ) ((charRep χ).comp φ) evalPair.flip
        continuous_of_discreteTopology h1 hρ) := by
    intro σ σ' e h1 h2 h
    subst e
    exact h
  exact gen _ _ e1 _ (fun g y x => evalPair_equiv (χ.comp φ) (ρ.comp φ) g x y) h
private theorem card_dual (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (ZMod p) M] [Finite M] :
    Nat.card (TDual (ZMod p) M) = Nat.card M :=
  (Nat.card_congr (Module.finBasis (ZMod p) M).toDualEquiv.toEquiv).symm
private theorem ex_dual (p : ℕ) (hp : p.Prime) (M M' : Type) [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    [AddCommGroup M'] [Finite M'] (b : M →+ M' →+ ZMod p) (hl : ∀ x, (∀ y, b x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, b x y = 0) → y = 0) : ∃ β : M' ≃+ TDual (ZMod p) M, ∀ y x, β y x = b x y := by
  haveI := Fact.mk hp
  letI : Module (ZMod p) M' := AddCommGroup.zmodModule fun y => hr _ fun x => by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  haveI : Finite (TDual (ZMod p) M) := GlobalTheory.DualSide.finite_TDual
  haveI : Finite (TDual (ZMod p) M') := GlobalTheory.DualSide.finite_TDual
  let f : M' →+ TDual (ZMod p) M :=
    { toFun := fun y => TDual.mk ((b.flip y).toZModLinearMap p)
      map_zero' := TDual.ext fun x => map_zero (b x)
      map_add' := fun y y' => TDual.ext fun x => map_add (b x) y y' }
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y h => hr y fun x => DFunLike.congr_fun h x
  have hg : Function.Injective fun x => (TDual.mk ((b x).toZModLinearMap p) : TDual (ZMod p) M') := fun x x' h =>
    sub_eq_zero.1 (hl _ fun y => by
      rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]; exact DFunLike.congr_fun h y)
  have h1 := Nat.card_le_card_of_injective _ hg
  rw [card_dual, ← card_dual p M] at h1
  exact ⟨AddEquiv.ofBijective f (hf.bijective_of_nat_card_le h1), fun _ _ => rfl⟩
private theorem mod_one (l : ℕ) [Fact l.Prime] (j : ZMod l →+* ZMod (l ^ 1)) (x : ℤ_[l]) :
    j (PadicInt.toZMod x) = PadicInt.toZModPow 1 x := by
  have hx := PadicInt.sub_zmodRepr_mem x
  have h1 : PadicInt.toZMod (x - (PadicInt.zmodRepr x : ℤ_[l])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hx
  have h2 : PadicInt.toZModPow 1 (x - (PadicInt.zmodRepr x : ℤ_[l])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]; exact hx
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2]
  simp only [map_natCast]
end
end

set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
noncomputable section
namespace UpperTheory.V.Pa
theorem _root_.solution :
    GreenbergWiles → LocalTateDuality → GlobalFiniteness → LocalFiniteness → ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (S : Set (HeightOneSpectrum (𝓞 F))) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (e : GS Ω S ≃ₜ* Γ) (ε : Γ →* ℤ_[l]ˣ) (W : Type) [Fintype W] (pl : W ≃ S) (A : W → ValuationSubring Ω) (D : W → Type) [∀ w, Group (D w)] [∀ w, TopologicalSpace (D w)] (ι : ∀ w, D w →* Γ) (α : ∀ w, D w ≃ₜ* Dec (F := F) (A w)) (d : ℕ) (ip : Fin d ≃ InfinitePlace F) (c : Fin d → G F Ω), l ≠ 2 → (∀ v : HeightOneSpectrum (𝓞 F), ((l : ℕ) : 𝓞 F) ∈ v.asIdeal → v ∈ S) → (∀ g, ε (e (toGS Ω S g)) = cycZ F Ω l g) → (∀ w, IsPlaceOver (A w) (pl w).1) → (∀ w g, ι w g = e (toGS Ω S (α w g : G F Ω))) → (∀ i, IsCCAt (ip i) (c i)) → GWBare ε D ι fun i => e (toGS Ω S (c i)) := by
  classical
  intro hGW hT hGF _ l _ F Ω _ _ _ _ _ _ S Γ _ _ _ e ε W _ pl A D _ _ ι α d ip c hl hS hε hA hι hc
  obtain ⟨T, rfl⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)), (T : Set _) = S :=
    ⟨(Set.finite_coe_iff.1 (Finite.of_equiv W pl)).toFinset, Set.Finite.coe_toFinset _⟩
  intro R M M' _ _ _ _ _ _ _ ρ ρ' b hLC hb
  have hp : l.Prime := Fact.out
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let j : ZMod l ≃+* ZMod (l ^ 1) := ZMod.ringEquivCongr (pow_one l).symm
  have hk : ∀ x : M, l ^ 1 • x = 0 := fun x => hb.left _ fun y => by
    rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, pow_one, ZMod.natCast_self, zero_mul]
  obtain ⟨_⟩ : Nonempty (Module (ZMod (l ^ 1)) M) := ⟨AddCommGroup.zmodModule hk⟩
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  let ρS : Representation (ZMod (l ^ 1)) (GS Ω (T : Set (HeightOneSpectrum (𝓞 F)))) M :=
    zrep (l ^ 1) ρ e.toMulEquiv.toMonoidHom
  have hρS : ∀ g m, ρS g m = ρ (e g) m := fun _ _ => rfl
  have hcont : ContAction ρS :=
    continuous_prod_of_discrete_right.2 fun m => (hLC m).continuous.comp e.continuous
  have hT' : ContainsAbove T l := hS
  obtain ⟨μ, hμ⟩ := GlobalTheory.Published.PoitouTate.exists_lift_cycMod (F := F) (Ω := Ω) (l := l) (r := 1) (S := T) hT'
  have hcont' : ContAction (twDual μ ρS) :=
    GlobalTheory.DualSide.contAction_twDual (GlobalTheory.Published.PoitouTate.contAction_charRep hμ) hcont
  have hμε : ∀ g, ((μ g : (ZMod (l ^ 1))ˣ) : ZMod (l ^ 1)) = j (epsBar ε (e g)) := fun g => by
    obtain ⟨g, rfl⟩ : ∃ s, toGS Ω _ s = g := QuotientGroup.mk_surjective g
    rw [epsBar, hε, ← MonoidHom.comp_apply, hμ]
    exact (mod_one l j.toRingHom _).symm
  obtain ⟨β, hβ⟩ := ex_dual (l ^ 1) (by rwa [pow_one]) M M' (b.compr₂ j.toAddMonoidHom)
    (fun x h => hb.left x fun y => j.injective ((h y).trans (map_zero j).symm))
    (fun y h => hb.right y fun x => j.injective ((h x).trans (map_zero j).symm))
  have hβ' : ∀ y x, β y x = j (b x y) := hβ
  have heq : ∀ g φ, β.symm (twDual μ ρS g φ) = ρ' (e g) (β.symm φ) := fun g φ => by
    obtain ⟨y, rfl⟩ := β.surjective φ
    rw [β.symm_apply_apply, β.symm_apply_eq]
    refine TDual.ext fun m => ?_
    rw [twDual_apply, hβ', hβ', hμε, ← map_mul, ← hb.equiv, hρS, map_inv e, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  let σ : T ≃ W := pl.symm
  let Av : T → ValuationSubring Ω := fun v => A (σ v)
  have hAv : ∀ v, IsPlaceOver (Av v) v.1 := fun v => by
    have := hA (σ v)
    rwa [show pl (σ v) = v from pl.apply_symm_apply v] at this
  haveI : Finite (TDual (ZMod (l ^ 1)) M) := GlobalTheory.DualSide.finite_TDual
  haveI := (hGF F Ω l 1 M T ρS one_pos hT' hcont).2.1
  haveI := (hGF F Ω l 1 _ T (twDual μ ρS) one_pos hT' hcont').2.1
  have key : ∀ v : T, Function.Injective (cupH1H1TwistedDual μ ρS (locFam T Av v) (hcont.comp' (continuous_locFam T Av v))) := fun v =>
    cup_inj μ ρS _ _ _ (by rw [← hμ]; rfl) (hT F Ω l 1 M (Av v) (ρS.comp (locFam T Av v)) v.1 one_pos (hAv v)
      (hcont.comp' (continuous_locFam T Av v))).2.2.1.1
  have harch : archH0Card T ρS (fun w => c (ip.symm w)) =
      ∏ i, Nat.card {m : M // ρ (e (toGS Ω _ (c i))) m = m} := by
    rw [archH0Card, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one,
      Finset.filter_true_of_mem fun w _ => IsTotallyReal.isReal w]
    exact Fintype.prod_equiv ip.symm _ _ fun w => rfl
  refine conc_congr ρS (twDual μ ρS) (locFam T Av) ρ ρ' ι _ e β.symm σ (fun v => α (σ v)) hρS heq
    (fun v g => hι _ g) ?_
  refine conc_core ρS (twDual μ ρS) (locFam T Av) (continuous_locFam T Av) _ hcont hcont'
    (perpCond μ ρS (locFam T Av) fun v => hcont.comp' (continuous_locFam T Av v)) (fun L v hL y hy => key v ?_) fun L => ?_
  · rw [map_zero]
    exact LinearMap.ext fun x => (mem_perpCond _ _ _ _ _ _ _).1 hy x (hL ▸ Submodule.mem_top)
  · have h := hGW F Ω l 1 M T ρS one_pos hl hT' hcont μ hμ Av hAv (fun w => c (ip.symm w))
      (fun w _ => by simpa using hc (ip.symm w)) L
    rw [← h, harch]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ Nat.card_pos))
end UpperTheory.V.Pa
