-- Prove2me | solution 1 for UpperTheory.V.Pa.norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:24:36.787155+00:00
-- url     : https://prove2.me/submissions/59f67d58-5de6-4c4c-bf68-8acade531303

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_6c.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_BlockForm
import Definitions.hex_f9.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FiniteOfGeneratedByOneElement
import Definitions.hex_73.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ResSqField
import Definitions.hex_8e.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_TwoBlock
import Definitions.hex_b6.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ZlUniq
import Definitions.hex_a7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SpanDesc
import Definitions.hex_e9.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SpanInt
import Definitions.hex_f8.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FlagBasis
import Definitions.hex_15.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ConjCont
import Definitions.hex_2e.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ClosedOfComb
import Definitions.hex_53.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SolBase
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_ed.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_ConjugationDescendsToSubring
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_2b.hex_58.Thm_Formalism_L2_Col_Sizes_a_pos
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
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
import Theorems.hex_b8.hex_cc.Thm_GlobalTheory_FrobInj_clear_den
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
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
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_50.hex_23.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_mul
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
import Theorems.hex_6f.hex_16.Thm_UpperTheory_V_CA_d_gext
import Theorems.hex_50.hex_30.Thm_UpperTheory_V_Pa_Det_blockForm
import Theorems.hex_18.hex_62.Thm_UpperTheory_V_Pa_Det_conjCont
import Theorems.hex_21.hex_13.Thm_UpperTheory_V_Pa_Det_flagBasis
import Theorems.hex_bd.hex_52.Thm_UpperTheory_V_Pa_Det_psiMu
import Theorems.hex_00.hex_13.Thm_UpperTheory_V_Pa_Det_resSq
import Theorems.hex_d4.hex_6e.Thm_UpperTheory_V_Pa_Det_solBase
import Theorems.hex_ae.hex_13.Thm_UpperTheory_V_Pa_Det_spanDesc
import Theorems.hex_c8.hex_75.Thm_UpperTheory_V_Pa_Det_spanInt
import Theorems.hex_26.hex_d1.Thm_UpperTheory_V_Pa_Det_sqExt
import Theorems.hex_9e.hex_77.Thm_UpperTheory_V_Pa_Det_twoBlock
import Theorems.hex_e7.hex_96.Thm_UpperTheory_V_Pa_Det_zlUniq
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
section SlopeTestRemainingChoices
variable {R S : Type} [CommRing R] [CommRing S] {n a : ℕ}
private theorem ev_mul {Y Z : Matrix (Fin n) (Fin n) R} (hY : Y ∈ Ev R R n a) (hZ : Z ∈ Ev R R n a) :
    Y * Z ∈ Ev R R n a := by
  intro i j
  refine ⟨fun _ => trivial, fun e => ?_⟩
  rw [Submodule.mem_bot, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : ((i : ℕ) < a ↔ (k : ℕ) < a)
  · have h0 : Z k j = 0 := (hZ k j).2 fun h' => e (h.trans h')
    rw [h0, mul_zero]
  · have h0 : Y i k = 0 := (hY i k).2 h
    rw [h0, zero_mul]
private theorem ev_tr {Y : Matrix (Fin n) (Fin n) R} (hY : Y ∈ Ev R R n a) : Yᵀ ∈ Ev R R n a :=
  fun i j => ⟨fun _ => trivial, fun e => (hY j i).2 fun h => e h.symm⟩
private theorem ev_map (f : R →+* S) {Z : Matrix (Fin n) (Fin n) R} (hZ : Z ∈ Ev R R n a) : Z.map f ∈ Ev S S n a := by
  intro i j
  refine ⟨fun _ => trivial, fun e => ?_⟩
  have h0 : Z i j = 0 := (hZ i j).2 e
  rw [Submodule.mem_bot, Matrix.map_apply, h0, map_zero]
private theorem span_conj {ι : Type} (r : ι → Matrix (Fin n) (Fin n) R) (T Ti : Matrix (Fin n) (Fin n) R)
    (h1 : Ti * T = 1) (hT : T ∈ Ev R R n a) (hTi : Ti ∈ Ev R R n a)
    (h : Submodule.span R (Set.range r) = Ev R R n a) :
    Submodule.span R (Set.range fun i => Ti * r i * T) = Ev R R n a := by
  let c : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R :=
    (LinearMap.mulRight R T).comp (LinearMap.mulLeft R Ti)
  have hc : ∀ Z, c Z = Ti * Z * T := fun Z => rfl
  have e : (Set.range fun i => Ti * r i * T) = c '' Set.range r := by
    rw [← Set.range_comp]; rfl
  rw [e, ← Submodule.map_span, h]
  apply le_antisymm
  · rintro _ ⟨Z, hZ, rfl⟩
    exact ev_mul (ev_mul hTi hZ) hT
  · intro Z hZ
    refine ⟨T * Z * Ti, ev_mul (ev_mul hT hZ) hTi, ?_⟩
    rw [hc]
    calc Ti * (T * Z * Ti) * T = (Ti * T) * Z * (Ti * T) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [h1, Matrix.one_mul, Matrix.mul_one]
private theorem form_conj (A B P T Ti : Matrix (Fin n) (Fin n) R) (u : R) (h1 : T * Ti = 1) (h : Aᵀ * P * B = u • P) :
    (Ti * A * T)ᵀ * (Tᵀ * P * T) * (Ti * B * T) = u • (Tᵀ * P * T) := by
  have h2 : Tiᵀ * Tᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  calc (Ti * A * T)ᵀ * (Tᵀ * P * T) * (Ti * B * T)
      = Tᵀ * (Aᵀ * (Tiᵀ * Tᵀ) * P * (T * Ti) * B) * T := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = u • (Tᵀ * P * T) := by
      rw [h1, h2, Matrix.mul_one, Matrix.mul_one, h, Matrix.mul_smul, Matrix.smul_mul]
private theorem form_map (f : R →+* S) (A B P : Matrix (Fin n) (Fin n) R) (u : R) (h : Aᵀ * P * B = u • P) :
    (A.map f)ᵀ * P.map f * B.map f = f u • P.map f := by
  rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
  ext i j
  simp
private theorem clear_den [IsDomain R] (M : Matrix (Fin n) (Fin n) (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧ ∃ P : Matrix (Fin n) (Fin n) R,
      P.map (algebraMap R (FractionRing R)) = algebraMap R (FractionRing R) d • M := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun p : Fin n × Fin n => M p.1 p.2)
  choose P hP using hd
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, Matrix.of fun a b => P (a, b), ?_⟩
  ext a b
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, hP, Algebra.smul_def]
  rfl
private theorem bdd_den [IsDomain R] (M N : Matrix (Fin n) (Fin n) (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧ ∀ (Z : Matrix (Fin n) (Fin n) R) i i', ∃ y : R,
      algebraMap R (FractionRing R) d * (M * Z.map (algebraMap R (FractionRing R)) * N) i i' =
        algebraMap R (FractionRing R) y := by
  obtain ⟨d, hd, P, hP⟩ := clear_den M
  obtain ⟨d', hd', P', hP'⟩ := clear_den N
  refine ⟨d * d', mul_ne_zero hd hd', fun Z i i' => ⟨(P * Z * P') i i', ?_⟩⟩
  have : (P * Z * P').map (algebraMap R (FractionRing R)) =
      algebraMap R (FractionRing R) (d * d') • (M * Z.map (algebraMap R (FractionRing R)) * N) := by
    rw [Matrix.map_mul, Matrix.map_mul, hP, hP', Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul]
  exact (congrFun (congrFun this i) i').symm
private theorem frac_ext [IsDomain R] [IsDomain S] (j : R →+* S) (hj : Function.Injective j) :
    ∃ f : FractionRing R →+* FractionRing S, ∀ y, f (algebraMap _ _ y) = algebraMap _ _ (j y) := by
  have hi : Function.Injective ((algebraMap S (FractionRing S)).comp j) :=
    (IsFractionRing.injective S (FractionRing S)).comp hj
  exact ⟨IsFractionRing.lift (K := FractionRing R) hi, fun y => IsFractionRing.lift_algebraMap hi y⟩
private theorem chi_ofRep {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) R) (g : G) :
    (GDet.ofRep ρ).chi (MonoidAlgebra.single g 1) = (ρ g).charpoly := by
  change (GDet.repAlg ρ (Polynomial R) _).det = _
  rw [map_sub, MonoidAlgebra.mapRingHom_single, Matrix.charpoly]
  congr 1
  ext i j : 2
  by_cases h : i = j <;> simp [GDet.repAlg, Matrix.charmatrix, h, Matrix.one_apply, Matrix.diagonal_apply]
private theorem map_ofRep {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) R)
    (f : R →+* S) : (GDet.ofRep ρ).map f = GDet.ofRep (f.mapMatrix.toMonoidHom.comp ρ) := by
  refine GDet.ext fun C _ _ x => ?_
  letI : Algebra R C := ((algebraMap S C).comp f).toAlgebra
  change (GDet.repAlg ρ C x).det = (GDet.repAlg _ C x).det
  congr 2
private theorem det_of_charpoly {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) R)
    (ρ' : G →* Matrix (Fin n) (Fin n) S) (f : R →+* S) (h : ∀ g, (ρ' g).charpoly = (ρ g).charpoly.map f) :
    GDet.ofRep ρ' = (GDet.ofRep ρ).map f := by
  rw [map_ofRep]
  refine UpperTheory.V.CA.d_gext _ _ fun g i _ _ => ?_
  rw [GDet.lam, GDet.lam, chi_ofRep, chi_ofRep, h, ← Matrix.charpoly_map]
  rfl
end SlopeTestRemainingChoices
private theorem conj_surj {l : ℕ} [Fact l.Prime] (F : GFrame l) : Function.Surjective F.conj := by
  intro g
  refine ⟨F.conj g, Subtype.ext ?_⟩
  change F.c * (F.c * g * F.c⁻¹) * F.c⁻¹ = g
  have h : F.c⁻¹ * F.c⁻¹ = 1 := by rw [← _root_.mul_inv_rev, F.c_sq, inv_one]
  calc F.c * (F.c * g * F.c⁻¹) * F.c⁻¹ = (F.c * F.c) * g * (F.c⁻¹ * F.c⁻¹) := by simp only [mul_assoc]
    _ = g := by rw [h, F.c_sq, one_mul, mul_one]
private theorem core {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    {n : ℕ} {r : Resid F O n} (x : Point r) (hl : l ≠ 2) (hn : 0 < n) (hx : x.TypeI ∨ x.TypeE) :
    ∃ (K' : Type) (_ : Field K') (_ : Finite K') (j : x.A →+* PowerSeries K')
      (f : x.Fr →+* FractionRing (PowerSeries K')) (a : ℕ) (T : GL (Fin n) (FractionRing (PowerSeries K')))
      (ρ' : F.G₀ →* GL (Fin n) (PowerSeries K')),
      Function.Injective j ∧ IsLocalHom j ∧ j.Finite ∧ (∀ y, f (algebraMap _ _ y) = algebraMap _ _ (j y)) ∧
      1 ≤ a ∧ a ≤ n ∧ (x.TypeI → a = n) ∧
      (∀ g, pushRep (algebraMap _ (FractionRing (PowerSeries K'))) ρ' g = T⁻¹ * pushRep f x.ρF g * T) ∧
      (T : Matrix (Fin n) (Fin n) (FractionRing (PowerSeries K')))ᵀ *
        ((x.P : Matrix (Fin n) (Fin n) x.A).map (algebraMap x.A x.Fr)).map f * T = 1 ∧
      (∀ g, mat ρ' g ∈ Ev (PowerSeries K') (PowerSeries K') n a) ∧
      Submodule.span (FractionRing (PowerSeries K'))
        ((fun g => (mat ρ' g).map (algebraMap (PowerSeries K') (FractionRing (PowerSeries K')))) '' (F.G' : Set F.G₀)) =
        Ev (FractionRing (PowerSeries K')) (FractionRing (PowerSeries K')) n a := by
  obtain ⟨a, Q, ha1, han, haI, hev, hspan, hH⟩ := Det.blockForm x hn hx
  obtain ⟨j₁, i₁, l₁, fin₁, hX⟩ := Det.sqExt (K := x.K)
  obtain ⟨K', _, _, j₂, i₂, l₂, fin₂, hsq⟩ := Det.resSq (K := x.K)
  obtain ⟨f₁, hf₁⟩ := frac_ext j₁ i₁
  obtain ⟨f₂, hf₂⟩ := frac_ext j₂ i₂
  have hch : CharP x.K l := (Det.zlUniq l).1 ((algebraMap O x.K).comp (algebraMap ℤ_[l] O))
  have h2 : (2 : x.K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : x.K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff x.K l] at h'
    exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  obtain ⟨d, hd, hden⟩ := bdd_den (R := x.A) (Q : Matrix (Fin n) (Fin n) x.Fr) ((Q⁻¹ : GL (Fin n) x.Fr) : Matrix (Fin n) (Fin n) x.Fr)
  let rQ : F.G₀ →* GL (Fin n) x.Fr := (MulAut.conj Q).toMonoidHom.comp x.ρF
  have hrQ : ∀ g, mat rQ g = (Q : Matrix (Fin n) (Fin n) x.Fr) * (mat x.ρ g).map (algebraMap x.A x.Fr) *
      ((Q⁻¹ : GL (Fin n) x.Fr) : Matrix (Fin n) (Fin n) x.Fr) := fun g => rfl
  set PF := (x.P : Matrix (Fin n) (Fin n) x.A).map (algebraMap x.A x.Fr) with hPF
  have hPd : PF.det ≠ 0 := (Matrix.isUnits_det_units (GeneralLinearGroup.map (algebraMap x.A x.Fr) x.P)).ne_zero
  have hQd : ((Q⁻¹ : GL (Fin n) x.Fr) : Matrix (Fin n) (Fin n) x.Fr).det ≠ 0 := (Matrix.isUnits_det_units Q⁻¹).ne_zero
  have hPs : PFᵀ = PF := by rw [hPF, ← transpose_map, x.symm]
  obtain ⟨Q', ρ', e1, e2, e3, e4⟩ := Det.twoBlock a j₁ f₁ j₂ f₂ rQ _ F.conj
    (fun g => ((F.eps O x.A g ^ (1 - (n : ℤ)) : x.Aˣ) : x.A)) d h2 hf₁ hf₂ hX hsq hd
    (fun g i i' => hden (mat x.ρ g) i i')
    (by rw [transpose_mul, transpose_mul, transpose_transpose, hPs, Matrix.mul_assoc])
    (by rw [det_mul, det_mul, det_transpose]; exact mul_ne_zero (mul_ne_zero hQd hPd) hQd)
    (conj_surj F)
    (fun g => by
      rw [hrQ, hrQ]
      exact form_conj _ _ _ _ _ _ (Units.inv_mul Q) (form_map _ _ _ _ _ (x.form g)))
    han hev hH
  have e2' : ∀ g, pushRep (algebraMap _ (FractionRing (PowerSeries K'))) ρ' g =
      Q'⁻¹ * pushRep (f₂.comp f₁) rQ g * Q' := fun g => by
    rw [mul_assoc, e2, inv_mul_cancel_left]
  refine ⟨K', inferInstance, inferInstance, j₂.comp j₁, f₂.comp f₁, a,
    GeneralLinearGroup.map (f₂.comp f₁) Q⁻¹ * Q', ρ', i₂.comp i₁, inferInstance, fin₂.comp fin₁,
    fun y => by rw [RingHom.comp_apply, hf₁, hf₂, RingHom.comp_apply], ha1, han, haI, fun g => ?_, ?_, e4, ?_⟩
  · rw [e2']
    change Q'⁻¹ * GeneralLinearGroup.map (f₂.comp f₁) (Q * x.ρF g * Q⁻¹) * Q' =
      _ * GeneralLinearGroup.map (f₂.comp f₁) (x.ρF g) * _
    simp only [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
  · rw [← e1, Units.val_mul, transpose_mul, Matrix.map_mul, Matrix.map_mul, transpose_map]
    simp only [Matrix.mul_assoc]
    rfl
  · have hi : ((Q'⁻¹ : GL (Fin n) (FractionRing (PowerSeries K'))) : Matrix (Fin n) (Fin n) (FractionRing (PowerSeries K'))) ∈
        Ev (FractionRing (PowerSeries K')) (FractionRing (PowerSeries K')) n a := by
      rw [Units.inv_eq_of_mul_eq_one_left e1]
      exact ev_mul (ev_tr e3) (ev_map _ hH)
    rw [Set.image_eq_range] at hspan ⊢
    have h3 := (Det.spanDesc (f₂.comp f₁) _ fun g : (F.G' : Set F.G₀) => hev g).1 hspan
    rw [← span_conj _ _ _ (Units.inv_mul Q') e3 hi h3]
    congr 2
    funext g
    exact congrArg Units.val (e2' g)
private theorem conjugation_descends_to_subring {E E' A ι : Type} [Field E] [Field E'] [CommRing A] {n : ℕ} (f : E →+* E') (φ : A →+* E')
    (hφ : Function.Injective φ) (T : GL (Fin n) E') (e : ι → E) (r : ι → Matrix (Fin n) (Fin n) E) (e' : ι → A)
    (r' : ι → Matrix (Fin n) (Fin n) A) (he : ∀ i, f (e i) = φ (e' i))
    (hm : ∀ i, (r' i).map φ = ((T⁻¹ : GL (Fin n) E') : Matrix (Fin n) (Fin n) E') * (r i).map f * T)
    (h : ∀ X : Matrix (Fin n) (Fin n) E, (∀ i, e i • (r i * X) = X * r i) → X = 0)
    (Z : Matrix (Fin n) (Fin n) A) (hZ : ∀ i, e' i • (r' i * Z) = Z * r' i) : Z = 0 := by
  have h0 := Det.solBase f e r h ((T : Matrix (Fin n) (Fin n) E') * Z.map φ * (T⁻¹ : GL (Fin n) E')) fun g => by
    have e1 := congrArg (fun Y => Matrix.map Y φ) (hZ g)
    simp only [Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_mul, hm, ← he] at e1
    have e2 := congrArg (fun Y => (T : Matrix (Fin n) (Fin n) E') * Y * (T⁻¹ : GL (Fin n) E')) e1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
      Matrix.mul_one] at e2 ⊢
    exact e2
  apply Matrix.map_injective hφ
  have e2 := congrArg (fun Y => ((T⁻¹ : GL (Fin n) E') : Matrix (Fin n) (Fin n) E') * Y *
    (T : Matrix (Fin n) (Fin n) E')) h0
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul] at e2
  exact e2.trans (Matrix.map_zero _ (map_zero _)).symm
end

set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    UpperTheory.V.Pa.Norm := by
  intro l _ F O _ _ _ n r x I hl hn hI hx
  obtain ⟨h1, hT, h3, h4⟩ : x.N1 ∧ (x.TypeI ∨ x.TypeE) ∧ x.N3 ∧ x.N4 :=
    hx.elim (fun h => ⟨h.1, .inl h.2.1, h.2.2⟩) fun h => ⟨h.1, .inr h.2.1, h.2.2⟩
  obtain ⟨K', _, _, j, f, a, T, ρ', jinj, jloc, jfin, hf, ha1, han, haI, hρ, hP, hev, hspan⟩ := core x hl hn hT
  letI : Algebra ℤ_[l] K' := ((PowerSeries.constantCoeff : PowerSeries K' →+* K').comp
    (j.comp ((algebraMap O x.A).comp (algebraMap ℤ_[l] O)))).toAlgebra
  have hch : CharP K' l := (Det.zlUniq l).1 (algebraMap ℤ_[l] K')
  have hl0 : (l : PowerSeries K') = 0 := by
    rw [← map_natCast (PowerSeries.C : K' →+* PowerSeries K'), CharP.cast_eq_zero, map_zero]
  have hl1 : (l : FractionRing (PowerSeries K')) = 0 := by
    rw [← map_natCast (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))), hl0, map_zero]
  have ι := IsFractionRing.injective (PowerSeries K') (FractionRing (PowerSeries K'))
  have ιM : Function.Injective fun Z : Matrix (Fin n) (Fin n) (PowerSeries K') =>
      Z.map (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))) := Matrix.map_injective ι
  have he : ∀ g, F.eps ℤ_[l] (PowerSeries K') g = Units.map (j : x.A →* PowerSeries K') (F.eps O x.A g) := fun g =>
    Units.ext (DFunLike.congr_fun ((Det.zlUniq l).2 ((algebraMap ℤ_[l] (PowerSeries K')).comp (algebraMap ℤ_[l] ℤ_[l]))
      (j.comp ((algebraMap O x.A).comp (algebraMap ℤ_[l] O))) hl0).1 ((F.ε g : ℤ_[l]ˣ) : ℤ_[l]))
  have heF : ∀ g, f ((F.eps O x.Fr g : x.Frˣ) : x.Fr) = algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))
      ((F.eps ℤ_[l] (PowerSeries K') g : (PowerSeries K')ˣ) : PowerSeries K') := fun g =>
    DFunLike.congr_fun ((Det.zlUniq l).2 (f.comp ((algebraMap O x.Fr).comp (algebraMap ℤ_[l] O)))
      ((algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))).comp
        ((algebraMap ℤ_[l] (PowerSeries K')).comp (algebraMap ℤ_[l] ℤ_[l]))) hl1).1 ((F.ε g : ℤ_[l]ˣ) : ℤ_[l])
  have hm : ∀ g, (mat ρ' g).map (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))) =
      ((T⁻¹ : GL (Fin n) (FractionRing (PowerSeries K'))) : Matrix (Fin n) (Fin n) (FractionRing (PowerSeries K'))) *
        (mat x.ρF g).map f * T := fun g => congrArg Units.val (hρ g)
  have hF : ∀ g, mat x.ρF g = (mat x.ρ g).map (algebraMap x.A x.Fr) := fun g => rfl
  have hfc : f.comp (algebraMap x.A x.Fr) = (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))).comp j :=
    RingHom.ext hf
  have hcp : ∀ g, (mat ρ' g).charpoly.map (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))) =
      (mat x.ρF g).charpoly.map f := fun g => by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hm, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
  have hu : Function.Injective (Units.map (j : x.A →* PowerSeries K')) := Units.map_injective jinj
  have hpush : ∀ {v} (χ χ' : F.Gv v →* x.Aˣ), pushCh j χ = pushCh j χ' → χ = χ' := fun χ χ' h =>
    MonoidHom.ext fun g => hu (DFunLike.congr_fun h g)
  have hfl : ∀ v, HasFlag (pushRep (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))) (ρ'.comp (F.φ v)))
      fun i => pushCh (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))) (pushCh j (x.ψ v i)) := by
    intro v
    obtain ⟨g₀, hg₀⟩ := x.flag v
    refine ⟨GeneralLinearGroup.map f g₀ * T, fun s => ?_⟩
    have e : GeneralLinearGroup.map f g₀ * T *
        pushRep (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))) (ρ'.comp (F.φ v)) s *
        (GeneralLinearGroup.map f g₀ * T)⁻¹ = GeneralLinearGroup.map f (g₀ * x.ρF (F.φ v s) * g₀⁻¹) := by
      change _ * pushRep (algebraMap (PowerSeries K') (FractionRing (PowerSeries K'))) ρ' (F.φ v s) * _ = _
      rw [hρ, map_mul, map_mul, map_inv]
      change _ * (_ * GeneralLinearGroup.map f (x.ρF (F.φ v s)) * _) * _ = _
      group
    rw [e]
    refine ⟨fun i k h => ?_, fun i => ?_⟩
    · exact (congrArg f ((hg₀ s).1 i k h)).trans (map_zero f)
    · exact (congrArg f ((hg₀ s).2 i)).trans (hf _)
  choose w ty hw htri using fun v => Det.flagBasis (a := a) (ρ'.comp (F.φ v)) (fun i => pushCh j (x.ψ v i))
    (fun g => hev _) (fun i k h => by_contra fun hik => (h1 v).1 i k hik (hpush _ _ h)) (hfl v)
  have hcont : ∀ i k, AdicCont (maximalIdeal (PowerSeries K')) fun g => mat ρ' g i k := by
    refine Det.conjCont j (fun g => mat x.ρ g) T (fun g => mat ρ' g) jloc x.cont fun g => ?_
    rw [hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, hF, Matrix.map_map, ← hfc]
    rfl
  have hform : F.IsForm ℤ_[l] n ρ' 1 := by
    intro g
    apply ιM
    have e := form_conj _ _ _ _ _ _ (Units.mul_inv T) (form_map f _ _ _ _ (form_map (algebraMap x.A x.Fr) _ _ _ _ (x.form g)))
    rw [hP, ← hF, ← hF, ← hm, ← hm, hf] at e
    simp only [Units.val_one, Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [e, he, ← map_zpow (Units.map (j : x.A →* PowerSeries K')), Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  have hine : ∀ u, ∀ g ∈ I u, ρ' g = 1 := by
    intro u g hg
    apply Units.ext
    apply ιM
    have e := hm g
    rw [hF] at e
    have e1 : mat x.ρ g = 1 := congrArg Units.val (x.ine u g (hI u hg))
    rw [e1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
      Units.inv_mul] at e
    exact e.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm
  have hN3 : ∀ U : Set F.G₀, IsOpen U → (U ∩ (F.G' : Set F.G₀)).Nonempty → ∃ σ ∈ U ∩ (F.G' : Set F.G₀),
      ((mat ρ' σ).charpoly.map (algebraMap (PowerSeries K') (FractionRing (PowerSeries K')))).Separable :=
    fun U hU hne => (h3 U hU hne).imp fun σ hσ => ⟨hσ.1, by rw [hcp]; exact hσ.2.map⟩
  refine ⟨{
      K := K', ρ := ρ', cont := hcont, form := hform, a := a, a_pos := ha1, a_le := han, blk := hev,
      span := Det.spanInt _ _ hspan, ine := hine, ψ := fun v i => pushCh j (x.ψ v i),
      ψ_mu := fun v i g hg => ?_, w := w, ty := ty, w_blk := hw, tri := htri,
      N1 := fun v => ⟨fun i k hik h => (h1 v).1 i k hik (hpush _ _ h), fun i k hik h => ?_⟩ },
    j, jinj, jloc, jfin, ?_, fun _ _ => rfl, ?_, ?_, haI⟩
  · change Units.map (j : x.A →* PowerSeries K') (x.ψ v i g) = 1
    rw [Det.psiMu x v i g hg, map_one]
  · refine (h1 v).2 i k hik (MonoidHom.ext fun g => hu ?_)
    have e : Units.map (j : x.A →* PowerSeries K') (x.ψ v i g) =
        Units.map (j : x.A →* PowerSeries K') (x.ψ v k g) * F.eps ℤ_[l] (PowerSeries K') (F.φ v g) :=
      DFunLike.congr_fun h g
    rw [e, he, ← map_mul]
    rfl
  · refine det_of_charpoly (mat x.ρ) (mat ρ') j fun g => Polynomial.map_injective _ ι ?_
    rw [hcp, hF, Matrix.charpoly_map, Polynomial.map_map, Polynomial.map_map, hfc]
  · exact hN3
  · intro Z hZ
    exact conjugation_descends_to_subring f _ ι T (fun g : F.D0 => ((F.eps O x.Fr g : x.Frˣ) : x.Fr)) (fun g => mat x.ρF g)
      (fun g => ((F.eps ℤ_[l] (PowerSeries K') g : (PowerSeries K')ˣ) : PowerSeries K')) (fun g => mat ρ' g)
      (fun g => heF g) (fun g => hm g) (fun X hX => h4 X fun g hg => hX ⟨g, hg⟩) Z fun g => hZ g g.2
end UpperTheory.V.Pa
