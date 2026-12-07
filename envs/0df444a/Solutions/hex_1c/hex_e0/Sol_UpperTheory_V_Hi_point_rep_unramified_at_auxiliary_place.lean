-- Prove2me | solution 1 for UpperTheory.V.Hi.point_rep_unramified_at_auxiliary_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:18:25.543489+00:00
-- url     : https://prove2.me/submissions/85005fc0-85f7-4ef2-a03b-8841b1b4b782

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_33.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCoefOf
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_70.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_LatInt
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_c8.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsNontrivialCharacterPgroup
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_2c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_MapApi
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Definitions.hex_13.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_PointRepUnramifiedAtAuxiliaryPlace
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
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
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
import Theorems.hex_0b.hex_e2.Thm_GlobalTheory_CompactRepField_exists_finiteDimensional_entries_mem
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
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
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
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_39.hex_35.Thm_GlobalTheory_ResidueRoot_norm_p_lt_one
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_61.hex_15.Thm_P2M_UpperTheory_V_abelian__dvr_finite_d78b2db94687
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
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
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
import Theorems.hex_9a.hex_69.Thm_UpperTheory_V_AlgebraTools_Det_mapApi
import Theorems.hex_fb.hex_02.Thm_UpperTheory_V_AlgebraTools_Det_repApi
import Theorems.hex_15.hex_7a.Thm_UpperTheory_V_GradeZeroInterpolatingElement_coPt
import Theorems.hex_3d.hex_e7.Thm_UpperTheory_V_Loc_decEmb
import Theorems.hex_99.hex_ad.Thm_UpperTheory_V_Loc_v0b
import Theorems.hex_c1.hex_2a.Thm_UpperTheory_V_Pa_Det_latInt
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_b8.hex_a3.Thm_UpperTheory_V_X_So_coefOf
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial IsLocalRing UpperTheory.V UpperTheory.V.W Topology
open UpperTheory.V.HV (Coef)
private theorem jv_small {l : ℕ} [hl : Fact l.Prime] (C : ℝ) : ∃ N : ℕ, ‖((l : PadicAlgCl l)) ^ N‖ * C ≤ 1 := by
  have hcast : ((l : PadicAlgCl l)) = (((l : ℚ_[l]) : PadicAlgCl l)) := by
    simp
  have hlt : ‖((l : PadicAlgCl l))‖ < 1 := by
    rw [hcast, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hpos : (0:ℝ) < 1 / (|C| + 1) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hlt
  refine ⟨N, ?_⟩
  rw [norm_pow]
  have h0 : 0 ≤ ‖((l : PadicAlgCl l))‖ ^ N := by positivity
  calc ‖((l : PadicAlgCl l))‖ ^ N * C ≤ ‖((l : PadicAlgCl l))‖ ^ N * |C| :=
        mul_le_mul_of_nonneg_left (le_abs_self C) h0
    _ ≤ 1 / (|C| + 1) * |C| := mul_le_mul_of_nonneg_right hN.le (abs_nonneg C)
    _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
private theorem isFractionRing_coef_of_mem_iff_norm_le_one {l : ℕ} [hl : Fact l.Prime] (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (c : Coef l)
    (hc : ∀ x, x ∈ c.O ↔ x ∈ E ∧ ‖x‖ ≤ 1) [Algebra c.O E]
    (hφ : ∀ a : c.O, ((algebraMap c.O E a : E) : PadicAlgCl l) = a) : IsFractionRing c.O E := by
  have hinj : Function.Injective (algebraMap c.O E) := by
    intro a b hab
    apply Subtype.ext
    rw [← hφ a, ← hφ b, hab]
  have hlO : ((l : PadicAlgCl l)) ∈ c.O := by
    exact Subalgebra.natCast_mem _ _
  have hl0 : ((l : PadicAlgCl l)) ≠ 0 := by
    exact_mod_cast hl.out.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
    refine IsUnit.mk0 _ ?_
    intro h0
    apply hx0
    apply hinj
    rw [h0, map_zero]
  · intro z
    obtain ⟨N, hN⟩ := jv_small (l := l) ‖(z : PadicAlgCl l)‖
    have hmem : (l : PadicAlgCl l) ^ N * z ∈ c.O := by
      rw [hc]
      refine ⟨E.mul_mem (pow_mem (E.natCast_mem l) N) z.2, ?_⟩
      rw [norm_mul]
      exact hN
    have hs : (⟨(l : PadicAlgCl l) ^ N, c.O.pow_mem hlO N⟩ : c.O) ∈ nonZeroDivisors c.O := by
      apply mem_nonZeroDivisors_of_ne_zero
      intro h
      apply pow_ne_zero N hl0
      exact congrArg Subtype.val h
    refine ⟨⟨⟨_, hmem⟩, ⟨_, hs⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, hφ]
    ring
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩
private theorem jv_model {l : ℕ} [hl : Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {n : ℕ}
    (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (c : Coef l) (hc : ∀ x, x ∈ c.O ↔ x ∈ E ∧ ‖x‖ ≤ 1)
    (r : G →* GL (Fin n) (PadicAlgCl l)) (hr : ∀ i j, Continuous fun g => (r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j)
    (hE : ∀ g i j, (r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j ∈ E) :
    ∃ (Q : GL (Fin n) (PadicAlgCl l)) (r₀ : G →* GL (Fin n) c.O),
      ∀ g, r g * Q = Q * pushRep (algebraMap c.O (PadicAlgCl l)) r₀ g := by
  classical
  letI : Algebra c.O E :=
    ((algebraMap c.O (PadicAlgCl l)).codRestrict E (fun a => ((hc a).1 a.2).1)).toAlgebra
  have hφ : ∀ a : c.O, ((algebraMap c.O E a : E) : PadicAlgCl l) = a := fun a => rfl
  haveI := isFractionRing_coef_of_mem_iff_norm_le_one E c hc hφ
  let ι : E →+* PadicAlgCl l := algebraMap E (PadicAlgCl l)
  have hι : ∀ e : E, ι e = (e : PadicAlgCl l) := fun e => rfl
  have hinjM : Function.Injective (ι.mapMatrix : Matrix (Fin n) (Fin n) E →+* _) := by
    intro A A' h
    ext i j
    have := congrFun (congrFun h i) j
    exact this
  let M : G →* Matrix (Fin n) (Fin n) E :=
    { toFun := fun g => Matrix.of fun i j => ⟨(r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j, hE g i j⟩
      map_one' := by
        apply hinjM
        ext i j
        simp [hι, Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' := by
        intro g h
        apply hinjM
        ext i j
        simp [hι, Matrix.mul_apply] }
  have hM : ∀ g, ι.mapMatrix (M g) = (r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) := by
    intro g
    ext i j
    rfl
  let rE : G →* GL (Fin n) E := M.toHomUnits
  have hb : ∀ i j, ∃ C : ℝ, ∀ g, ‖(r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j‖ ≤ C := by
    intro i j
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isCompact_range (hr i j)).isBounded
    exact ⟨C, fun g => hC _ ⟨g, rfl⟩⟩
  choose C hC using hb
  obtain ⟨N, hN⟩ := jv_small (l := l) (∑ i, ∑ j, |C i j|)
  have hbd : ∀ g i j, ‖(r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j‖ ≤ ∑ i, ∑ j, |C i j| := by
    intro g i j
    refine (hC i j g).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, |C i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hlO : ((l : PadicAlgCl l)) ∈ c.O := Subalgebra.natCast_mem _ _
  have hl0 : ((l : PadicAlgCl l)) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  let d : c.O := ⟨(l : PadicAlgCl l) ^ N, c.O.pow_mem hlO N⟩
  have hd : d ≠ 0 := by
    intro h
    apply pow_ne_zero N hl0
    exact congrArg Subtype.val h
  have hint : ∀ g i j, ∃ a : c.O, algebraMap c.O E d * (rE g : Matrix (Fin n) (Fin n) E) i j = algebraMap c.O E a := by
    intro g i j
    have hmem : (l : PadicAlgCl l) ^ N * (r g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j ∈ c.O := by
      rw [hc]
      refine ⟨E.mul_mem (pow_mem (E.natCast_mem l) N) (hE g i j), ?_⟩
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbd g i j) (norm_nonneg _)).trans hN
    exact ⟨⟨_, hmem⟩, Subtype.ext rfl⟩
  obtain ⟨Q, r₀, hQ⟩ := Pa.Det.latInt rE d hd hint
  refine ⟨Matrix.GeneralLinearGroup.map ι Q, r₀, fun g => ?_⟩
  have key := congrArg (Matrix.GeneralLinearGroup.map ι) (hQ g)
  rw [map_mul, map_mul] at key
  have h1 : Matrix.GeneralLinearGroup.map ι (rE g) = r g := by
    ext i j
    rfl
  have h2 : Matrix.GeneralLinearGroup.map ι (pushRep (algebraMap c.O E) r₀ g) =
      pushRep (algebraMap c.O (PadicAlgCl l)) r₀ g := by
    ext i j
    rfl
  rw [h1, h2] at key
  exact key
private theorem jv_cont {l : ℕ} [hl : Fact l.Prime] {G : Type} [TopologicalSpace G]
    (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (c : Coef l) (hc : ∀ x, x ∈ c.O ↔ x ∈ E ∧ ‖x‖ ≤ 1)
    (f : G → c.O) (hf : Continuous fun g => (f g : PadicAlgCl l)) (N : ℕ) :
    IsLocallyConstant fun g => Ideal.Quotient.mk (maximalIdeal c.O ^ N) (f g) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible c.O
  have hm : maximalIdeal c.O ^ N = Ideal.span {ϖ ^ N} := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow]
  have hne : ((ϖ ^ N : c.O) : PadicAlgCl l) ≠ 0 := by
    have h0 : ϖ ^ N ≠ 0 := pow_ne_zero _ hϖ.ne_zero
    exact fun h => h0 (Subtype.ext h)
  have hδ : 0 < ‖((ϖ ^ N : c.O) : PadicAlgCl l)‖ := norm_pos_iff.2 hne
  have key : ∀ z : c.O, ‖(z : PadicAlgCl l)‖ < ‖((ϖ ^ N : c.O) : PadicAlgCl l)‖ →
      z ∈ maximalIdeal c.O ^ N := by
    intro z hz
    rw [hm, Ideal.mem_span_singleton']
    have hq : (z : PadicAlgCl l) / ((ϖ ^ N : c.O) : PadicAlgCl l) ∈ c.O := by
      rw [hc]
      refine ⟨E.div_mem ((hc _).1 z.2).1 ((hc _).1 (ϖ ^ N).2).1, ?_⟩
      rw [norm_div, div_le_one hδ]
      exact hz.le
    refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
    show (z : PadicAlgCl l) / ((ϖ ^ N : c.O) : PadicAlgCl l) * ((ϖ ^ N : c.O) : PadicAlgCl l) = z
    exact div_mul_cancel₀ _ hne
  rw [IsLocallyConstant.iff_exists_open]
  intro g0
  refine ⟨(fun g => (f g : PadicAlgCl l)) ⁻¹' Metric.ball (f g0 : PadicAlgCl l) ‖((ϖ ^ N : c.O) : PadicAlgCl l)‖,
    Metric.isOpen_ball.preimage hf, Metric.mem_ball_self hδ, ?_⟩
  intro g hg
  rw [Ideal.Quotient.eq]
  apply key
  simpa [dist_eq_norm] using hg
private theorem norm_algebraMap_padicInt_padicAlgCl_le_one' {l : ℕ} [Fact l.Prime] (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖ ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (PadicAlgCl l), PadicAlgCl.norm_extends]
  simpa using a.norm_le_one
private theorem norm_coe_coef_integer_le_one {l : ℕ} [Fact l.Prime] (c : Coef l) (x : c.O) :
    ‖(x : PadicAlgCl l)‖ ≤ 1 := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[l]) (M := c.O)
  have hM : ∀ z : c.O, ‖(z : PadicAlgCl l)‖ ≤ 1 + ∑ t ∈ s, ‖(t : PadicAlgCl l)‖ := by
    intro z
    have hz : z ∈ Submodule.span ℤ_[l] (s : Set c.O) := by
      rw [hs]
      trivial
    induction hz using Submodule.span_induction with
    | mem t ht =>
      have : ‖(t : PadicAlgCl l)‖ ≤ ∑ t ∈ s, ‖(t : PadicAlgCl l)‖ :=
        Finset.single_le_sum (f := fun t : c.O => ‖(t : PadicAlgCl l)‖) (fun _ _ => norm_nonneg _) ht
      linarith
    | zero =>
      have : (0 : ℝ) ≤ ∑ t ∈ s, ‖(t : PadicAlgCl l)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      simp only [ZeroMemClass.coe_zero, norm_zero]
      linarith
    | add a b _ _ ha hb =>
      rw [Subalgebra.coe_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
    | smul a z _ hz =>
      rw [Subalgebra.coe_smul, Algebra.smul_def, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_algebraMap_padicInt_padicAlgCl_le_one' a)).trans hz
  by_contra h
  push_neg at h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 + ∑ t ∈ s, ‖(t : PadicAlgCl l)‖) h
  have := hM (x ^ k)
  rw [SubmonoidClass.coe_pow, norm_pow] at this
  linarith
private theorem exists_finiteDimensional_ge_forall_coef_integer_mem {l : ℕ} [Fact l.Prime] (c : Coef l)
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] :
    ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ K ≤ E ∧
      ∀ x : c.O, (x : PadicAlgCl l) ∈ E := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[l]) (M := c.O)
  set S : Set (PadicAlgCl l) := (fun t : c.O => (t : PadicAlgCl l)) '' (s : Set c.O)
  haveI : Finite S := Set.Finite.image _ s.finite_toSet
  haveI : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨K ⊔ IntermediateField.adjoin ℚ_[l] S, inferInstance, le_sup_left, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ_[l] (s : Set c.O) := by
    rw [hs]
    trivial
  induction hx using Submodule.span_induction with
  | mem t ht =>
    exact (le_sup_right : IntermediateField.adjoin ℚ_[l] S ≤ _)
      (IntermediateField.subset_adjoin _ _ ⟨t, ht, rfl⟩)
  | zero => exact zero_mem _
  | add a b _ _ ha hb =>
    rw [Subalgebra.coe_add]
    exact add_mem ha hb
  | smul a z _ hz =>
    rw [Subalgebra.coe_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (PadicAlgCl l)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) hz
private theorem resid_h4_lemma_6 {l : ℕ} [Fact l.Prime] (c c' : Coef l) (hle : c.O ≤ c'.O)
    (R : Type) [CommRing R] [Algebra c.O R] [Alg.IsCO c.O R] (y : R →ₐ[c.O] PadicAlgCl l) (a : R) (t : c'.O)
    (ht : (t : PadicAlgCl l) = y a) :
    haveI := isLocalHom_inclusion_coef_of_le c c' hle
    residue c'.O t = ResidueField.map (Subalgebra.inclusion hle).toRingHom (Alg.res c.O R a) := by
  haveI := isLocalHom_inclusion_coef_of_le c c' hle
  obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (Alg.res c.O R a)
  have hres : ∀ x : R, ResidueField.map (algebraMap c.O R) (Alg.res c.O R x) = residue R x := by
    intro x
    simp only [Alg.res]
    exact (RingEquiv.ofBijective _ (Alg.resMap_bijective c.O R)).apply_symm_apply _
  have hm : a - algebraMap c.O R b ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← hres, map_sub, AlgHom.commutes, ResidueField.algebraMap_eq, hb, sub_self,
      map_zero]
  obtain ⟨-, a0, ha0, -, hbd⟩ := (GradeZeroInterpolatingElement.coPt c R).1 y
  have hn : ‖y (a - algebraMap c.O R b)‖ < 1 :=
    (hbd 1 _ (by rwa [pow_one])).trans_lt (by rwa [pow_one])
  have hy : y (a - algebraMap c.O R b) =
      ((t - (Subalgebra.inclusion hle).toRingHom b : c'.O) : PadicAlgCl l) := by
    rw [map_sub, AlgHom.commutes, ← ht]
    rfl
  have hmax : t - (Subalgebra.inclusion hle).toRingHom b ∈ maximalIdeal c'.O := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 := norm_coe_coef_integer_le_one c' (↑u⁻¹ : c'.O)
    have h2 : ((↑u : c'.O) : PadicAlgCl l) * ((↑u⁻¹ : c'.O) : PadicAlgCl l) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]
      rfl
    rw [hu, ← hy] at h2
    have h3 := congrArg norm h2
    rw [norm_mul, norm_one] at h3
    have := mul_le_of_le_one_right (norm_nonneg (y (a - algebraMap c.O R b))) h1
    linarith
  have h0 := (residue_eq_zero_iff _).2 hmax
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, ← ResidueField.map_residue, hb]
private theorem jv_local {p l : ℕ} [Fact p.Prime] [hl : Fact l.Prime] (hpl : p ≠ l) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (φ : G →* GQ p) (hφ : IsOpenEmbedding φ) (c : Coef l) (R : Type) [CommRing R]
    [Algebra c.O R] [Alg.IsCO c.O R] (y : R →ₐ[c.O] PadicAlgCl l) {n : ℕ} (ρ : G →* GL (Fin n) (PadicAlgCl l)) (hρ : Continuous ρ)
    (κ : G →* (ResidueField c.O)ˣ) (hκ : ∀ g, φ g ∈ Loc.Iq p → κ g = 1)
    (hω : ∃ g, residue c.O (algebraMap ℤ_[l] c.O (Loc.cyc p l (φ g) : ℤ_[l])) ≠ 1) (χ : G → R[X])
    (h1 : ∀ g, (χ g).map (y : R →+* PadicAlgCl l) = (mat ρ g).charpoly)
    (h2 : ∀ g, (χ g).map (Alg.res c.O R : R →+* ResidueField c.O) = (X - C (κ g : ResidueField c.O)) ^ n) :
    ∀ g, φ g ∈ Loc.Iq p → ρ g = 1 := by
  have hρe : ∀ i j, Continuous fun g => (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j :=
    fun i j => (Units.continuous_val.comp hρ).matrix_elem i j
  obtain ⟨K, hKfd, hK⟩ := GlobalTheory.CompactRepField.exists_finiteDimensional_entries_mem l G n ρ hρe
  obtain ⟨E, hEfd, hKE, hcE⟩ := exists_finiteDimensional_ge_forall_coef_integer_mem c K
  obtain ⟨c', hc'⟩ := X.So.coefOf l E
  have hle : c.O ≤ c'.O := fun x hx => (hc' x).2 ⟨hcE ⟨x, hx⟩, norm_coe_coef_integer_le_one c ⟨x, hx⟩⟩
  obtain ⟨Q, r₀, hQ⟩ := jv_model E c' hc' ρ hρe (fun g i j => hKE (hK g i j))
  obtain ⟨hcomp, hfin, hlmem, -, -, -⟩ := abelian₂.dvr_finite l c'.O
  haveI := hcomp
  haveI := hfin
  haveI : CharP (ResidueField c'.O) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (by
    rw [← map_natCast (residue c'.O)]
    exact (residue_eq_zero_iff _).2 hlmem)
  haveI := isLocalHom_inclusion_coef_of_le c c' hle
  have hconj : ∀ g, pushRep (algebraMap c'.O (PadicAlgCl l)) r₀ g = Q⁻¹ * ρ g * Q := by
    intro g
    rw [mul_assoc, hQ g, ← mul_assoc, inv_mul_cancel, one_mul]
  have hcont : ∀ i j, Continuous fun g => ((r₀ g : Matrix (Fin n) (Fin n) c'.O) i j : PadicAlgCl l) := by
    intro i j
    have e : (fun g => ((r₀ g : Matrix (Fin n) (Fin n) c'.O) i j : PadicAlgCl l)) = fun g =>
        (((Q⁻¹ : GL (Fin n) (PadicAlgCl l)) : Matrix (Fin n) (Fin n) (PadicAlgCl l)) *
          (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) * (Q : Matrix (Fin n) (Fin n) (PadicAlgCl l))) i j := by
      funext g
      rw [← Units.val_mul, ← Units.val_mul, ← hconj g]
      rfl
    rw [e]
    exact ((continuous_const.matrix_mul (Units.continuous_val.comp hρ)).matrix_mul continuous_const).matrix_elem i j
  have hcp : ∀ g, ((r₀ g : Matrix (Fin n) (Fin n) c'.O).charpoly).map (algebraMap c'.O (PadicAlgCl l)) =
      (χ g).map (y : R →+* PadicAlgCl l) := by
    intro g
    rw [← Matrix.charpoly_map, h1 g]
    have e : (r₀ g : Matrix (Fin n) (Fin n) c'.O).map (algebraMap c'.O (PadicAlgCl l)) =
        ((Q : Matrix (Fin n) (Fin n) (PadicAlgCl l)))⁻¹ * (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl l)) *
          (Q : Matrix (Fin n) (Fin n) (PadicAlgCl l)) := by
      rw [← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul, ← hconj g]
      rfl
    rw [e, Matrix.charpoly_units_conj']
    rfl
  set ιr := ResidueField.map (Subalgebra.inclusion hle).toRingHom with hιr
  set κ' : G →* (ResidueField c'.O)ˣ := (Units.map ιr.toMonoidHom).comp κ with hκ'
  have hred : ∀ g, ((r₀ g : Matrix (Fin n) (Fin n) c'.O).map (residue c'.O)).charpoly =
      (X - C (κ' g : ResidueField c'.O)) ^ n := by
    intro g
    rw [Matrix.charpoly_map]
    have e : ((r₀ g : Matrix (Fin n) (Fin n) c'.O).charpoly).map (residue c'.O) =
        ((χ g).map (Alg.res c.O R : R →+* ResidueField c.O)).map ιr := by
      ext k
      rw [coeff_map, coeff_map, coeff_map]
      apply resid_h4_lemma_6 c c' hle R y
      have := congrArg (fun p => p.coeff k) (hcp g)
      simp only [coeff_map] at this
      exact this
    rw [e, h2 g]
    simp [hκ', Polynomial.map_pow]
  have hω' : ∃ g, residue c'.O ↑(Loc.cycA p l c'.O (φ g)) ≠ 1 := by
    obtain ⟨g, hg⟩ := hω
    refine ⟨g, fun h => hg ?_⟩
    have e : (↑(Loc.cycA p l c'.O (φ g)) : c'.O) =
        (Subalgebra.inclusion hle).toRingHom (algebraMap ℤ_[l] c.O (Loc.cyc p l (φ g) : ℤ_[l])) := rfl
    rw [e, ← ResidueField.map_residue] at h
    apply ιr.injective
    rw [h, map_one]
  have key := (Loc.v0b hpl φ hφ c'.O κ' (fun g hg => by simp [hκ', hκ g hg]) hω' r₀
    (fun N i j => jv_cont E c' hc' _ (hcont i j) N) hred).1
  intro g hg
  have hp1 : pushRep (algebraMap c'.O (PadicAlgCl l)) r₀ g = 1 := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    show algebraMap c'.O (PadicAlgCl l) ((r₀ g : Matrix (Fin n) (Fin n) c'.O) i j) = _
    rw [key g hg, Units.val_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have e := hQ g
  rw [hp1, mul_one] at e
  exact mul_right_cancel (e.trans (one_mul Q).symm)
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial IsLocalRing UpperTheory.V UpperTheory.V.W Topology
open UpperTheory.V.HV (Coef)
namespace UpperTheory.V.Hi
theorem _root_.solution {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω]
    [IsAlgClosure L Ω] {s : HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} (hn : 1 ≤ n) {r : Resid V.frame c.O n} (B : UniversalOrdinaryDeterminantRing r)
    (h : r.V0ok) (x : B.B →ₐ[c.O] PadicAlgCl l) (ρ : V.frame.G₀ →* GL (Fin n) (PadicAlgCl l)) (hρ : Continuous ρ)
    (hx : B.u.D.map (x : B.B →+* PadicAlgCl l) = GDet.ofRep (mat ρ)) : ∀ g ∈ V.frame.I0, ρ g = 1 := by
  intro g hg
  change g ∈ Subgroup.map V.pr (Ine (s.A s.v0)) at hg
  obtain ⟨d, hd, rfl⟩ := hg
  haveI : Fact s.p.Prime := ⟨s.p_prime⟩
  have hpv : ((s.p : ℕ) : 𝓞 (Lp L)) ∈ s.v0.asIdeal := by
    have hcard : Nat.card (𝓞 (Lp L) ⧸ s.v0.asIdeal) = s.p := s.norm_v0_eq_one
    haveI : Finite (𝓞 (Lp L) ⧸ s.v0.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact s.p_prime.ne_zero)
    letI := Fintype.ofFinite (𝓞 (Lp L) ⧸ s.v0.asIdeal)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hcard, Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero _
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨j, hj⟩ := (Loc.decEmb (F := Lp L) (Ω := Ω) (v := s.p)).1 (s.A s.v0) s.v0 (s.hA s.v0) hpv
  obtain ⟨-, φ, hφo, -, -, hIne, hcyc, -⟩ := (Loc.decEmb (F := Lp L) (Ω := Ω) (v := s.p)).2 j
  have hDr : Dec (Loc.placeJ j) ≤ (resP L Ω).range := hj ▸ s.19 s.v0 (Or.inr (Or.inr rfl))
  obtain ⟨ψ0, hψ0⟩ : ∃ ψ0 : ↥(Dec (Loc.placeJ j)) →* V.frame.G₀,
      ∀ x, (ψ0 x).1 = toGS Ω V.S' (x : G (Lp L) Ω) :=
    ⟨MonoidHom.codRestrict ((toGS Ω V.S').comp (Dec (Loc.placeJ j)).subtype) V.η.ker
      (fun x => (V.6 x).2 (hDr x.2)), fun _ => rfl⟩
  have hpr : ∀ x : ↥(Dec (Loc.placeJ j)), ∃ e : G L Ω, e ∈ Dec (s.A s.v0) ∧
      resP L Ω e = x ∧ ψ0 x = V.pr e := by
    intro x
    obtain ⟨e, he⟩ := hDr x.2
    refine ⟨e, ?_, he, ?_⟩
    · have hx := x.2
      rw [← he, hj] at hx
      exact hx
    · apply Subtype.ext
      rw [hψ0, ← he]
      rfl
  have hψc : Continuous ψ0 := by
    apply continuous_induced_rng.2
    exact ((continuous_toGS Ω V.S').comp continuous_subtype_val).congr (fun t => (hψ0 t).symm)
  haveI : CompactSpace ↥(Dec (Loc.placeJ j)) :=
    isCompact_iff_compactSpace.1 (isClosed_Dec (F := Lp L) (Loc.placeJ j)).isCompact
  have hD0 : ∀ x : ↥(Dec (Loc.placeJ j)), ψ0 x ∈ V.frame.D0 := by
    intro x
    obtain ⟨e, he, -, hx⟩ := hpr x
    rw [hx]
    exact Subgroup.mem_map_of_mem _ he
  have hIq : ∀ t : ↥(Dec (Loc.placeJ j)), φ t ∈ Loc.Iq s.p → ψ0 t ∈ V.frame.I0 := by
    intro t ht
    obtain ⟨e, -, he, hte⟩ := hpr t
    rw [hte]
    refine Subgroup.mem_map_of_mem _ ?_
    have h1 := (hIne t).1 ht
    rw [← he, hj] at h1
    exact h1
  delta Resid.V0ok at h
  obtain ⟨hI0, hDeq, g1, hg1, hg1e⟩ := h
  have i0 : Fin n := ⟨0, hn⟩
  have hκ : ∀ t, φ t ∈ Loc.Iq s.p → ((r.chib i0).comp ψ0) t = 1 := fun t ht => hI0 i0 (hIq t ht)
  change g1 ∈ Subgroup.map V.pr (Dec (s.A s.v0)) at hg1
  obtain ⟨e1, he1, rfl⟩ := hg1
  have hω : ∃ t, residue c.O (algebraMap ℤ_[l] c.O (Loc.cyc s.p l (φ t) : ℤ_[l])) ≠ 1 := by
    refine ⟨⟨resP L Ω e1, by rw [hj]; exact he1⟩, ?_⟩
    rw [hcyc l]
    intro hcon
    apply hg1e
    apply Units.ext
    delta GFrame.eps
    have hε1 : (V.frame.ε (V.pr e1).1 : ℤ_[l]ˣ) = cycZ (Lp L) Ω l (resP L Ω e1) :=
      DFunLike.congr_fun V.hε (resP L Ω e1)
    simp only [pushCh, MonoidHom.comp_apply, Units.coe_map, Subgroup.coe_subtype, hε1,
      MonoidHom.coe_coe, RingHom.comp_apply, Units.val_one, IsLocalRing.ResidueField.algebraMap_eq]
    change ((residue c.O).comp (algebraMap ℤ_[l] c.O)) ((V.frame.ε (V.pr e1).1 : ℤ_[l]ˣ) : ℤ_[l]) = 1
    rw [hε1, RingHom.comp_apply]
    exact hcon
  have hs : ∀ (A' : Type) [CommRing A'] (f : B.B →+* A') (t : ↥(Dec (Loc.placeJ j))),
      MonoidAlgebra.mapRingHom V.frame.G₀ f (MonoidAlgebra.single (ψ0 t) 1) = MonoidAlgebra.single (ψ0 t) 1 := by
    intro A' _ f t
    simp [MonoidAlgebra.mapRingHom]
  have key := jv_local (p := s.p) (l := l) s.p_ne φ hφo c B.B x (ρ.comp ψ0) (hρ.comp hψc)
    ((r.chib i0).comp ψ0) hκ hω (fun t => B.u.D.chi (MonoidAlgebra.single (ψ0 t) 1)) ?_ ?_
  · have hdD : resP L Ω d ∈ Dec (Loc.placeJ j) := by
      rw [hj]
      exact Ine_le_Dec _ hd
    have hφt : φ ⟨resP L Ω d, hdD⟩ ∈ Loc.Iq s.p := by
      rw [hIne]
      show resP L Ω d ∈ Ine (Loc.placeJ j)
      rw [hj]
      exact hd
    have h0 := key _ hφt
    have hψt : ψ0 ⟨resP L Ω d, hdD⟩ = V.pr d := by
      apply Subtype.ext
      rw [hψ0]
      rfl
    rw [MonoidHom.comp_apply, hψt] at h0
    exact h0
  · intro t
    have e := (AlgebraTools.Det.mapApi B.u.D (x : B.B →+* PadicAlgCl l)).1 (MonoidAlgebra.single (ψ0 t) 1)
    rw [hs, hx] at e
    rw [← e, (AlgebraTools.Det.repApi (mat ρ)).2.1]
    rfl
  · intro t
    have e := (AlgebraTools.Det.mapApi B.u.D (Alg.res c.O B.B : B.B →+* ResidueField c.O)).1
      (MonoidAlgebra.single (ψ0 t) 1)
    rw [hs, B.u.red] at e
    rw [← e]
    delta Resid.Dbar
    rw [(AlgebraTools.Det.repApi (diagRep r.chib)).2.1]
    change (Matrix.diagonal fun i => ((r.chib i (ψ0 t) : (ResidueField c.O)ˣ) : ResidueField c.O)).charpoly = _
    rw [Matrix.charpoly_diagonal]
    have hc : ∀ i, r.chib i (ψ0 t) = r.chib i0 (ψ0 t) := fun i => hDeq _ (hD0 t) i i0
    simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, MonoidHom.comp_apply]
end UpperTheory.V.Hi
