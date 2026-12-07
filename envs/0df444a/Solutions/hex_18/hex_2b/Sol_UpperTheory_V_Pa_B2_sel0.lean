-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.sel0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:35:34.184687+00:00
-- url     : https://prove2.me/submissions/6696dbfd-96b7-452c-8101-5fc9900e0e39

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_63.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_CardSelmerMulCardBoundaryLeCardSelmerMatrix
import Definitions.hex_95.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_FiniteSelmerModuleOfFiniteCohomology
import Definitions.hex_78.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_FiniteTruncatedLocallyConstantMatrixSolutions
import Definitions.hex_94.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelLin
import Definitions.hex_ac.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelMap
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_4d.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ImgCard
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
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
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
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
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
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
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_11.hex_e3.Thm_UpperTheory_V_Pa_adicLC
import Theorems.hex_00.hex_81.Thm_UpperTheory_V_Pa_am_fin
import Theorems.hex_7b.hex_1b.Thm_UpperTheory_V_Pa_sel_lin
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_4f.hex_69.Thm_UpperTheory_card_selmer_mul_card_boundary_le_card_selmerMatrix
import Theorems.hex_b3.hex_5c.Thm_UpperTheory_finite_selmerModule_of_finite_cohomology
import Theorems.hex_b4.hex_d9.Thm_UpperTheory_finite_truncated_locallyConstant_matrix_solutions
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
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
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
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
section
variable {l : ℕ} [Fact l.Prime] (F : GFrame l) (n a : ℕ)
variable {n} {R R' : Type} [CommRing R] [CommRing R']
  (ρ : F.G₀ → Matrix (Fin n) (Fin n) R) (w wi : F.Vl → Matrix (Fin n) (Fin n) R)
private theorem eqn_map (p : R →+* R') (f : F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) R) (j : Jx F n a) :
    eqn F a (fun g => (ρ g).map p) (fun v => (w v).map p) (fun v => (wi v).map p) (fun y => (f y).map p) j =
      p (eqn F a ρ w wi f j) := by
  cases j with
  | ev y i j _ => rfl
  | ine u g hg i j => rfl
  | coc g h i j =>
    simp only [eqn]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add, ← Matrix.map_sub, Matrix.map_apply]
    all_goals intro a₁ a₂
    all_goals first | exact map_sub p a₁ a₂ | exact map_add p a₁ a₂
  | pol g i j =>
    simp only [eqn]
    rw [← Matrix.transpose_map, ← Matrix.map_add, Matrix.map_apply]
    intro a₁ a₂
    exact map_add p a₁ a₂
  | loc v g i j _ =>
    simp only [eqn, dY]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub, ← Matrix.map_sub, ← Matrix.map_mul,
      ← Matrix.map_mul, Matrix.map_apply]
    all_goals intro a₁ a₂
    all_goals exact map_sub p a₁ a₂
private theorem eqn_iff (A : Type) [CommRing A] [Algebra A R] (f : F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) R) :
    (∀ j, eqn F a ρ w wi f j = 0) ↔ (∀ g, f (.inl g) ∈ Od A R n a) ∧
      (∀ g h, f (.inl (g * h)) = f (.inl g) + ρ g * f (.inl h) * ρ g⁻¹) ∧
      (∀ g, f (.inl (F.conj g)) = -(f (.inl g))ᵀ) ∧ (∀ u, ∀ g ∈ F.Iu u, f (.inl g) = 0) ∧
      ∀ v, f (.inr v) ∈ Od A R n a ∧ LocAt F ρ w wi (fun g => f (.inl g)) v (f (.inr v)) := by
  have hmem : ∀ Z : Matrix (Fin n) (Fin n) R,
      Z ∈ Od A R n a ↔ ∀ i j : Fin n, ((i : ℕ) < a ↔ (j : ℕ) < a) → Z i j = 0 := by
    intro Z
    constructor
    · intro hZ i j hij
      exact (Submodule.mem_bot A).mp ((hZ i j).1 hij)
    · intro hZ i j
      exact ⟨fun hij => (Submodule.mem_bot A).mpr (hZ i j hij), fun _ => Submodule.mem_top⟩
  constructor
  · intro H
    have hev : ∀ y, f y ∈ Od A R n a := by
      intro y
      rw [hmem]
      intro i j hij
      exact H (.ev y i j hij)
    refine ⟨fun g => hev _, fun g h => ?_, fun g => ?_, fun u g hg => ?_, fun v => ⟨hev _, fun g => ⟨?_, ?_⟩⟩⟩
    · ext i j
      have e := H (.coc g h i j)
      simp only [eqn, Matrix.sub_apply] at e
      rw [Matrix.add_apply]
      simpa [Matrix.add_apply] using sub_eq_zero.mp e
    · ext i j
      have e := H (.pol g i j)
      simp only [eqn, Matrix.add_apply, Matrix.transpose_apply] at e
      rw [Matrix.neg_apply, Matrix.transpose_apply]
      exact eq_neg_of_add_eq_zero_left e
    · ext i j
      exact H (.ine u g hg i j)
    · intro i j hji
      exact H (.loc v g i j (Or.inl hji))
    · intro hg i
      exact H (.loc v g i i (Or.inr ⟨rfl, hg⟩))
  · rintro ⟨h1, h2, h3, h4, h5⟩ j
    cases j with
    | ev y i j h =>
      cases y with
      | inl g => exact (hmem _).mp (h1 g) i j h
      | inr v => exact (hmem _).mp (h5 v).1 i j h
    | coc g h i j =>
      simp only [eqn, Matrix.sub_apply]
      rw [h2 g h]
      exact sub_self _
    | pol g i j =>
      simp only [eqn, Matrix.add_apply, Matrix.transpose_apply]
      rw [h3 g, Matrix.neg_apply, Matrix.transpose_apply, neg_add_cancel]
    | ine u g hg i j =>
      simp only [eqn]
      rw [h4 u g hg, Matrix.zero_apply]
    | loc v g i j h =>
      simp only [eqn]
      rcases h with h | ⟨rfl, hg⟩
      · exact ((h5 v).2 g).1 i j h
      · exact ((h5 v).2 g).2 hg j
end
private theorem img_card {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n) (k : Kap x) (m : ℕ)
    (T : Set (F.G₀ → Matrix (Fin n) (Fin n) (x.Am m)))
    (hT : ∀ z ∈ T, ∃ (c : Fin k.g → x.A) (b : F.G₀ → Matrix (Fin n) (Fin n) x.A),
      b ∈ Bd F (x.ρX x.A) (Od x.A x.A n x.a) ∧
      z = fun g => ((∑ j, c j • k.κ j + b) g).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m}))) :
    T.ncard ≤ (Bd F (x.ρX (x.Am m)) (Od x.A (x.Am m) n x.a)).ncard * Nat.card x.K ^ (k.g * m) := by
  classical
  haveI : Finite (x.Am m) := (am_fin l F n x m 0).1
  set π : x.A →+* x.Am m := Ideal.Quotient.mk (Ideal.span {x.t ^ m}) with hπ
  set Bm := Bd F (x.ρX (x.Am m)) (Od x.A (x.Am m) n x.a) with hBm
  let Φ : (Fin k.g → x.Am m) × (F.G₀ → Matrix (Fin n) (Fin n) (x.Am m)) →
      (F.G₀ → Matrix (Fin n) (Fin n) (x.Am m)) :=
    fun p g => ∑ j, p.1 j • (k.κ j g).map π + p.2 g
  have hred : ∀ b ∈ Bd F (x.ρX x.A) (Od x.A x.A n x.a), (fun g => (b g).map π) ∈ Bm := by
    rintro b ⟨Y, hY, hT, rfl⟩
    refine ⟨Y.map π, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨fun hij => ?_, fun _ => Submodule.mem_top⟩
      have h0 : Y i j = 0 := (Submodule.mem_bot x.A).mp ((hY i j).1 hij)
      rw [Submodule.mem_bot, Matrix.map_apply, h0, map_zero]
    · ext i j
      have := congrFun (congrFun hT i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      simp [Matrix.transpose_apply, Matrix.map_apply, this]
    · funext g
      simp only [dY, NP.ρX]
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply]
      rw [map_sub, map_mul, map_mul]
      simp [RingHom.mapMatrix_apply, Matrix.map_map, hπ, Ideal.Quotient.algebraMap_eq]
  have hsub : T ⊆ Φ '' (Set.univ ×ˢ Bm) := by
    intro z hz
    obtain ⟨c, b, hb, rfl⟩ := hT z hz
    refine ⟨(fun j => π (c j), fun g => (b g).map π), ⟨Set.mem_univ _, hred b hb⟩, ?_⟩
    funext g
    ext i j
    simp [Φ, Matrix.sum_apply, map_sum, Finset.sum_apply, Matrix.map_apply]
  have hfinB : Bm.Finite := by
    refine (Set.finite_range (fun Y : Matrix (Fin n) (Fin n) (x.Am m) => dY F (x.ρX (x.Am m)) Y)).subset ?_
    rintro z ⟨Y, _, _, rfl⟩
    exact ⟨Y, rfl⟩
  have hfinP : (Set.univ ×ˢ Bm : Set ((Fin k.g → x.Am m) × (F.G₀ → Matrix (Fin n) (Fin n) (x.Am m)))).Finite :=
    Set.finite_univ.prod hfinB
  calc T.ncard ≤ (Φ '' (Set.univ ×ˢ Bm)).ncard := Set.ncard_le_ncard hsub (hfinP.image Φ)
    _ ≤ (Set.univ ×ˢ Bm).ncard := Set.ncard_image_le hfinP
    _ = (Set.univ : Set (Fin k.g → x.Am m)).ncard * Bm.ncard := Set.ncard_prod
    _ = Bm.ncard * Nat.card x.K ^ (k.g * m) := by
      rw [Set.ncard_univ, Nat.card_fun, (am_fin l F n x m 0).2.1, Nat.card_fin, ← pow_mul]
      ring
private theorem sel_cnt {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n) (k : Kap x)
    (h1 : (SelZ F x.t (x.ρX (x.Am 1)) (x.wX (x.Am 1)) (x.wiX (x.Am 1)) (Od x.A (x.Am 1) n x.a)).Finite) :
    ∃ C : ℕ, ∀ m, (SelZ F x.t (x.ρX (x.Am m)) (x.wX (x.Am m)) (x.wiX (x.Am m)) (Od x.A (x.Am m) n x.a)).ncard ≤
      (Bd F (x.ρX (x.Am m)) (Od x.A (x.Am m) n x.a)).ncard * Nat.card x.K ^ (k.g * m + C) := by
  classical
  haveI : Fintype F.Vl := F.finV
  obtain ⟨⟨Ssel, hSsel⟩, ⟨Sbd, hSbd⟩⟩ :=
    sel_lin l F n x.A x.A x.t (x.ρX x.A) (x.wX x.A) (x.wiX x.A) (Od x.A x.A n x.a)
  have memSel : ∀ z, z ∈ Ssel ↔ z ∈ SelZ F x.t (x.ρX x.A) (x.wX x.A) (x.wiX x.A) (Od x.A x.A n x.a) := by
    intro z
    rw [← SetLike.mem_coe, hSsel]
  have memBd : ∀ z, z ∈ Sbd ↔ z ∈ Bd F (x.ρX x.A) (Od x.A x.A n x.a) := by
    intro z
    rw [← SetLike.mem_coe, hSbd]
  let Linl : (F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) x.A) →ₗ[x.A] (F.G₀ → Matrix (Fin n) (Fin n) x.A) :=
    LinearMap.funLeft x.A (Matrix (Fin n) (Fin n) x.A) Sum.inl
  let Φ := eqnL F x.a (x.ρX x.A) (x.wX x.A) (x.wiX x.A)
  let B : Submodule x.A (F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) x.A) :=
    Ssel.comap Linl ⊓ LinearMap.ker Φ ⊓ (Submodule.span x.A (Set.range k.κ) ⊔ Sbd).comap Linl
  let Sol : (m : ℕ) → Set (F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) (x.Am m)) := fun m =>
    {fb | (∀ i j, IsLocallyConstant fun g => fb (Sum.inl g) i j) ∧
      ∀ j, eqn F x.a (x.ρX (x.Am m)) (x.wX (x.Am m)) (x.wiX (x.Am m)) fb j = 0}
  have hρ : ∀ m, (fun g => (x.ρX x.A g).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m}))) = x.ρX (x.Am m) := by
    intro m
    funext g
    simp [NP.ρX, Matrix.map_map, Ideal.Quotient.algebraMap_eq]
  have hw : ∀ m, (fun v => (x.wX x.A v).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m}))) = x.wX (x.Am m) := by
    intro m
    funext v
    simp [NP.wX, Matrix.map_map, Ideal.Quotient.algebraMap_eq]
  have hwi : ∀ m, (fun v => (x.wiX x.A v).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m}))) = x.wiX (x.Am m) := by
    intro m
    funext v
    simp [NP.wiX, Matrix.map_map, Ideal.Quotient.algebraMap_eq]
  have hmap : ∀ m (f : F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) x.A) j,
      eqn F x.a (x.ρX (x.Am m)) (x.wX (x.Am m)) (x.wiX (x.Am m))
        (fun y => (f y).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m}))) j =
        Ideal.Quotient.mk (Ideal.span {x.t ^ m}) (Φ f j) := by
    intro m f j
    rw [← hρ m, ← hw m, ← hwi m]
    exact eqn_map F x.a (x.ρX x.A) (x.wX x.A) (x.wiX x.A) _ f j
  have hnil : ∀ m, (algebraMap x.A (x.Am m) x.t) ^ m = 0 := by
    intro m
    rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have toSel : ∀ m (fb : F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) (x.Am m)), fb ∈ Sol m →
      (fun g => fb (Sum.inl g)) ∈ SelZ F x.t (x.ρX (x.Am m)) (x.wX (x.Am m)) (x.wiX (x.Am m)) (Od x.A (x.Am m) n x.a) := by
    rintro m fb ⟨hlc, he⟩
    obtain ⟨hV, hcoc, hconj, hine, hloc⟩ := (eqn_iff F x.a _ _ _ x.A fb).mp he
    exact ⟨hV, fun i j => (adicLC F.G₀ (x.Am m) _ m _ (hnil m)).mpr (hlc i j), hcoc, hconj, hine,
      fun v => ⟨fb (Sum.inr v), (hloc v).1, (hloc v).2⟩⟩
  have fromSel : ∀ m z, z ∈ SelZ F x.t (x.ρX (x.Am m)) (x.wX (x.Am m)) (x.wiX (x.Am m)) (Od x.A (x.Am m) n x.a) →
      z ∈ (fun fb => fb ∘ Sum.inl) '' Sol m := by
    rintro m z ⟨hV, hc, hcoc, hconj, hine, hloc⟩
    choose Y hY hL using hloc
    refine ⟨Sum.elim z Y, ⟨fun i j => (adicLC F.G₀ (x.Am m) _ m _ (hnil m)).mp (hc i j), ?_⟩, rfl⟩
    exact (eqn_iff F x.a _ _ _ x.A (Sum.elim z Y)).mpr ⟨hV, hcoc, hconj, hine, fun v => ⟨hY v, hL v⟩⟩
  have hiff : ∀ m fb, fb ∈ Sol m ↔ (∀ i j, IsLocallyConstant fun g => fb (Sum.inl g) i j) ∧
      ∃ f : F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) x.A,
        (∀ y, (f y).map (Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ m})) = fb y) ∧
        ∀ j, Φ f j ∈ Ideal.span {PowerSeries.X ^ m} := by
    intro m fb
    constructor
    · rintro ⟨hlc, he⟩
      have hs := Ideal.Quotient.mk_surjective (I := Ideal.span {x.t ^ m})
      refine ⟨hlc, fun y => (fb y).map (Function.surjInv hs), fun y => ?_, fun j => ?_⟩
      · ext i j
        simp [Matrix.map_apply, Function.surjInv_eq hs]
      · rw [← Ideal.Quotient.eq_zero_iff_mem]
        have e := hmap m (fun y => (fb y).map (Function.surjInv hs)) j
        have hfb : (fun y => ((fb y).map (Function.surjInv hs)).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m}))) = fb := by
          funext y
          ext i j
          simp [Matrix.map_apply, Function.surjInv_eq hs]
        rw [hfb, he j] at e
        exact e.symm
    · rintro ⟨hlc, f, hf, hΦ⟩
      refine ⟨hlc, fun j => ?_⟩
      have e := hmap m f j
      have hfb : (fun y => (f y).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m}))) = fb := funext hf
      rw [hfb] at e
      rw [e, Ideal.Quotient.eq_zero_iff_mem]
      exact hΦ j
  have hSol1 : (Sol 1).Finite := by
    haveI : Finite (x.Am 1) := (am_fin l F n x 1 0).1
    let e := Equiv.sumArrowEquivProdArrow F.G₀ F.Vl (Matrix (Fin n) (Fin n) (x.Am 1))
    refine ((h1.prod (Set.finite_univ (α := F.Vl → Matrix (Fin n) (Fin n) (x.Am 1)))).preimage
      e.injective.injOn).subset ?_
    intro fb hfb
    exact ⟨toSel 1 fb hfb, Set.mem_univ _⟩
  have hB1 : ∀ f ∈ B, (∀ i j, UpperTheory.V.Alg.AdicCont (Ideal.span {PowerSeries.X}) fun g => f (Sum.inl g) i j) ∧
      Φ f = 0 := by
    rintro f ⟨⟨hs, hk⟩, _⟩
    have hs' := (memSel _).mp hs
    refine ⟨fun i j => ?_, hk⟩
    have := hs'.2.1 i j
    simpa [Linl, LinearMap.funLeft_apply] using this
  have hB2 : ∀ f : F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) x.A,
      (∀ i j, UpperTheory.V.Alg.AdicCont (Ideal.span {PowerSeries.X}) fun g => f (Sum.inl g) i j) →
      Φ f = 0 → ∃ s : ℕ, (PowerSeries.X : PowerSeries x.K) ^ s • f ∈ B := by
    intro f hc hΦ
    have he : ∀ j, eqn F x.a (x.ρX x.A) (x.wX x.A) (x.wiX x.A) f j = 0 := fun j => congrFun hΦ j
    obtain ⟨hV, hcoc, hconj, hine, hloc⟩ := (eqn_iff F x.a _ _ _ x.A f).mp he
    have hz : Linl f ∈ SelZ F x.t (x.ρX x.A) (x.wX x.A) (x.wiX x.A) (Od x.A x.A n x.a) := by
      refine ⟨hV, fun i j => ?_, hcoc, hconj, hine, fun v => ⟨f (Sum.inr v), (hloc v).1, (hloc v).2⟩⟩
      exact hc i j
    obtain ⟨s, c, hsc⟩ := k.gen _ hz
    refine ⟨s, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · show Linl ((PowerSeries.X : PowerSeries x.K) ^ s • f) ∈ Ssel
      rw [map_smul]
      exact Ssel.smul_mem _ ((memSel _).mpr hz)
    · show Φ ((PowerSeries.X : PowerSeries x.K) ^ s • f) = 0
      rw [map_smul, hΦ, smul_zero]
    · show Linl ((PowerSeries.X : PowerSeries x.K) ^ s • f) ∈ Submodule.span x.A (Set.range k.κ) ⊔ Sbd
      rw [map_smul]
      refine Submodule.mem_sup.mpr ⟨∑ j, c j • k.κ j, ?_, _, (memBd _).mpr hsc, ?_⟩
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · show ∑ j, c j • k.κ j + (x.t ^ s • Linl f - ∑ j, c j • k.κ j) = (PowerSeries.X : PowerSeries x.K) ^ s • Linl f
        abel
  obtain ⟨C, hC⟩ := UpperTheory.finite_truncated_locallyConstant_matrix_solutions x.K n F.G₀ (F.G₀ ⊕ F.Vl) (Jx F n x.a) Sum.inl Φ B Sol hiff hSol1 hB1 hB2
  refine ⟨C, fun m => ?_⟩
  obtain ⟨hfin, hle⟩ := hC m
  have hT : ∀ z ∈ ((fun (f : F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) x.A) (g : F.G₀) =>
        (f (Sum.inl g)).map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries x.K) ^ m}))) ''
        (B : Set (F.G₀ ⊕ F.Vl → Matrix (Fin n) (Fin n) x.A))),
      ∃ (c : Fin k.g → x.A) (b : F.G₀ → Matrix (Fin n) (Fin n) x.A),
        b ∈ Bd F (x.ρX x.A) (Od x.A x.A n x.a) ∧
        z = fun g => ((∑ j, c j • k.κ j + b) g).map (Ideal.Quotient.mk (Ideal.span {x.t ^ m})) := by
    rintro z ⟨f, ⟨_, hsp⟩, rfl⟩
    obtain ⟨p, hp, b, hb, hpb⟩ := Submodule.mem_sup.mp hsp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun x.A).mp hp
    refine ⟨c, b, (memBd _).mp hb, ?_⟩
    funext g
    have := congrFun hpb g
    simp only [Linl, LinearMap.funLeft_apply] at this
    rw [this]
  calc (SelZ F x.t (x.ρX (x.Am m)) (x.wX (x.Am m)) (x.wiX (x.Am m)) (Od x.A (x.Am m) n x.a)).ncard
      ≤ ((fun fb => fb ∘ Sum.inl) '' Sol m).ncard :=
        Set.ncard_le_ncard (fun z hz => fromSel m z hz) (hfin.image _)
    _ ≤ _ * Nat.card x.K ^ C := hle
    _ ≤ ((Bd F (x.ρX (x.Am m)) (Od x.A (x.Am m) n x.a)).ncard * Nat.card x.K ^ (k.g * m)) * Nat.card x.K ^ C :=
        Nat.mul_le_mul_right _ (img_card x k m _ hT)
    _ = _ := by rw [pow_add, mul_assoc]
end

set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
namespace UpperTheory.V.Pa.B2
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (d : ℕ) (dv : L.Vl → ℕ), l ≠ 2 → CohAx G0 d dv → ∃ C : ℕ, ∀ (e : ℕ) (D : Dat x.A (plOf G0)), IsOd (Glob.Hom.refl G0) x (x.Am e) D → Nat.card D.Sel ≤ Nat.card x.K ^ (k.g * e + C) := by
  intro l _ L G0 n x k d dv hl hc
  have hS : ∀ e, SelM (Glob.Hom.refl G0) x (x.Am e) =
      SelZ G0.frame x.t (x.ρX (x.Am e)) (x.wX (x.Am e)) (x.wiX (x.Am e)) (Od x.A (x.Am e) n x.a) := fun e => rfl
  have hB : ∀ e, BdM (Glob.Hom.refl G0) x (x.Am e) = Bd G0.frame (x.ρX (x.Am e)) (Od x.A (x.Am e) n x.a) :=
    fun e => rfl
  have hfinM : ∀ e, (SelM (Glob.Hom.refl G0) x (x.Am e)).Finite :=
    fun e => UpperTheory.finite_selmerModule_of_finite_cohomology l L G0 G0 (Glob.Hom.refl G0) n x e hc.fin
  obtain ⟨C, hC⟩ := sel_cnt x k (by rw [← hS 1]; exact hfinM 1)
  refine ⟨C, fun e D hD => ?_⟩
  have h1 := UpperTheory.card_selmer_mul_card_boundary_le_card_selmerMatrix l L G0 G0 (Glob.Hom.refl G0) n x e D hl hD (hfinM e)
  rw [hS e, hB e] at h1
  have h2 := hC e
  haveI : Finite (x.Am e) := (am_fin l G0.frame n x e 0).1
  have hfinB : (Bd G0.frame (x.ρX (x.Am e)) (Od x.A (x.Am e) n x.a)).Finite := by
    refine (Set.finite_range (fun Y : Matrix (Fin n) (Fin n) (x.Am e) => dY G0.frame (x.ρX (x.Am e)) Y)).subset ?_
    rintro z ⟨Y, _, _, rfl⟩
    exact ⟨Y, rfl⟩
  have hpos : 0 < (Bd G0.frame (x.ρX (x.Am e)) (Od x.A (x.Am e) n x.a)).ncard := by
    rw [Set.ncard_pos hfinB]
    refine ⟨dY G0.frame (x.ρX (x.Am e)) 0, 0, Submodule.zero_mem _, by simp, rfl⟩
  have h3 := h1.trans h2
  rw [mul_comm ((Bd G0.frame (x.ρX (x.Am e)) (Od x.A (x.Am e) n x.a)).ncard)] at h3
  exact Nat.le_of_mul_le_mul_right h3 hpos
end UpperTheory.V.Pa.B2
