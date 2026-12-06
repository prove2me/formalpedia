-- Prove2me | solution 1 for UpperTheory.Cb.spherical_operators_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:34.359042+00:00
-- url     : https://prove2.me/submissions/1477feb5-8f05-4c6b-81ba-ba2df0080835

import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_ba.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntPolyEsymmEqPowerSumMultisetStatement
import Definitions.hex_7b.hex_57.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ElementarySymmetricInverse
import Definitions.hex_4e.hex_54.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SphericalOperatorsExist
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_ee.hex_ec.Thm_Formalism_UG_P_finite_support_cosets
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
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
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_25.hex_90.Thm_GlobalTheory_LFun_exists_isUnifV
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_ad.hex_7b.Thm_GlobalTheory_LocGL_levelZeroMap_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_16.Thm_GlobalTheory_SatInd_exists_hasSatGL_of_isIrreducible
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_e9.hex_de.Thm_GlobalTheory_T_exists_intPoly_esymm_eq_powerSum_multiset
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
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_a7.hex_0f.Thm_UpperTheory_Reformulated_B_EsymmMapInvMulProd_esymm_inv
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
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk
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
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.levelZeroMap_apply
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


section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.CuspRep GlobalTheory.PRep
noncomputable section
namespace UpperTheory.Cb.SphericalHeckeOperators₂
section Conv
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
private theorem cv_mem (R : Subring ℂ) {A B : G →₀ ℂ} (hA : ∀ g, A g ∈ R) (hB : ∀ g, B g ∈ R) (x : G) :
    cv A B x ∈ R := by
  classical
  simp only [cv, Finsupp.sum, Finsupp.finset_sum_apply]
  refine R.sum_mem fun g _ => R.sum_mem fun h _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact R.mul_mem (hA g) (hB h)
  · exact R.zero_mem
private theorem opOf_eq (ρ : Representation ℂ G V) (f : G →₀ ℂ) (v : V) :
    opOf ρ f v = Finsupp.linearCombination ℂ (fun g => ρ g v) f :=
  (Finsupp.linearCombination_apply ℂ f).symm
private theorem opOf_add (ρ : Representation ℂ G V) (A B : G →₀ ℂ) (v : V) :
    opOf ρ (A + B) v = opOf ρ A v + opOf ρ B v := by
  simp only [opOf_eq, map_add]
private theorem opOf_smul (ρ : Representation ℂ G V) (c : ℂ) (A : G →₀ ℂ) (v : V) :
    opOf ρ (c • A) v = c • opOf ρ A v := by
  simp only [opOf_eq, map_smul]
private theorem opOf_single (ρ : Representation ℂ G V) (g : G) (c : ℂ) (v : V) :
    opOf ρ (Finsupp.single g c) v = c • ρ g v := by
  simp only [opOf_eq, Finsupp.linearCombination_single]
private theorem opOf_vsmul (ρ : Representation ℂ G V) (A : G →₀ ℂ) (c : ℂ) (v : V) :
    opOf ρ A (c • v) = c • opOf ρ A v := by
  simp only [opOf, Finsupp.sum, Finset.smul_sum, map_smul]
  exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _
private theorem opOf_zero (ρ : Representation ℂ G V) (A : G →₀ ℂ) : opOf ρ A (0 : V) = 0 := by
  simp [opOf]
private theorem opOf_cv (ρ : Representation ℂ G V) (A B : G →₀ ℂ) (v : V) :
    opOf ρ (cv A B) v = opOf ρ A (opOf ρ B v) := by
  rw [opOf_eq, cv]
  simp only [Finsupp.sum, map_sum, Finsupp.linearCombination_single]
  simp only [opOf, Finsupp.sum, map_sum, Finset.smul_sum, map_smul, map_mul, Module.End.mul_apply, mul_smul]
private theorem poly_op (R : Subring ℂ) {I : Type} (f : I → G →₀ ℂ) (hf : ∀ i g, f i g ∈ R) (P : MvPolynomial I ℤ) :
    ∃ F : G →₀ ℂ, (∀ g, F g ∈ R) ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (v : V)
      (z : I → ℂ), (∀ i, opOf ρ (f i) v = z i • v) → opOf ρ F v = MvPolynomial.aeval z P • v := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    refine ⟨Finsupp.single 1 (n : ℂ), fun g => ?_, fun V _ _ ρ v z _ => ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact intCast_mem R n
      · exact R.zero_mem
    · rw [opOf_single]
      simp
  | add p r hp hr =>
    obtain ⟨F₁, a₁, b₁⟩ := hp
    obtain ⟨F₂, a₂, b₂⟩ := hr
    refine ⟨F₁ + F₂, fun g => R.add_mem (a₁ g) (a₂ g), fun V _ _ ρ v z h => ?_⟩
    rw [opOf_add, b₁ V ρ v z h, b₂ V ρ v z h, map_add, add_smul]
  | mul_X p i hp =>
    obtain ⟨F, a, b⟩ := hp
    refine ⟨cv F (f i), cv_mem R a (hf i), fun V _ _ ρ v z h => ?_⟩
    rw [opOf_cv, h i, opOf_vsmul, b V ρ v z h, map_mul, MvPolynomial.aeval_X, smul_smul, mul_comm]
private theorem pow_op (R : Subring ℂ) (a n : ℕ) (hn : 1 ≤ n) (t : Fin (a + 1) → G →₀ ℂ) (ht : ∀ j g, t j g ∈ R) :
    ∃ F : G →₀ ℂ, (∀ g, F g ∈ R) ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (v : V)
      (s : Multiset ℂ), Multiset.card s = a → (∀ j : Fin (a + 1), opOf ρ (t j) v = s.esymm j • v) →
      opOf ρ F v = (s.map (· ^ n)).sum • v := by
  obtain ⟨P, hP⟩ := GlobalTheory.T.exists_intPoly_esymm_eq_powerSum_multiset a n hn
  obtain ⟨F, h1, h2⟩ := poly_op R t ht P
  refine ⟨F, h1, fun V _ _ ρ v s hs h => ?_⟩
  rw [h2 V ρ v (fun j => s.esymm j) h, hP s hs]
end Conv
section Sym
private theorem esymm_cons (x : ℂ) (s : Multiset ℂ) (j : ℕ) :
    (x ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + x * s.esymm j := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]
private theorem esymm_zero (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]
private theorem esymm_of_lt {s : Multiset ℂ} {j : ℕ} (h : Multiset.card s < j) : s.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]
private theorem esymm_scale (c : ℂ) (s : Multiset ℂ) : ∀ j, (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
  induction s using Multiset.induction_on with
  | empty =>
    intro j
    cases j with
    | zero => simp [esymm_zero]
    | succ j =>
      have e : (0 : Multiset ℂ).esymm (j + 1) = 0 := esymm_of_lt (by simp)
      simp [e]
  | cons x s ih =>
    intro j
    cases j with
    | zero => simp [esymm_zero]
    | succ j =>
      rw [Multiset.map_cons, esymm_cons, ih, ih, esymm_cons]
      ring
private theorem esymm_inv (s : Multiset ℂ) (h : ∀ x ∈ s, x ≠ 0) :
    ∀ j ≤ Multiset.card s, (s.map (·⁻¹)).esymm j * s.prod = s.esymm (Multiset.card s - j) :=
  _root_.UpperTheory.Reformulated.B.EsymmMapInvMulProd.esymm_inv s h
end Sym
section Local
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
private theorem normV_eq : normV w = Formalism.UG.qV E w := by
  simp [normV, Formalism.UG.qV, Ideal.absNorm_apply, Submodule.cardQuot_apply]
private theorem exists_Tj_op (R : Subring ℂ) {ϖ : w.adicCompletion E} (hϖ : Formalism.UG.IsUnifV E w ϖ) (j : ℕ) :
    ∃ f : GL (Fin a) (w.adicCompletion E) →₀ ℂ, (∀ g, f g ∈ R) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin a) (w.adicCompletion E)) V) (x : V),
        opOf ρ f x = GlobalTheory.LFun.heckeVec ρ (GlobalTheory.LFun.KGL w a) (Formalism.UG.Tj ℂ a (Formalism.UG.Ov E w) ϖ j) x := by
  classical
  have hm := GlobalTheory.LFun.Tj_mem_hecke (n := a) hϖ j
  have hfin := Formalism.UG.P.finite_support_cosets (Formalism.UG.Final.GLintComm E w a) hm.2
  have hR : ∀ g, Formalism.UG.Tj ℂ a (Formalism.UG.Ov E w) ϖ j g ∈ R := fun g => by
    simp only [Formalism.UG.Tj, Set.indicator_apply]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  refine ⟨∑ c ∈ hfin.toFinset, Finsupp.single c.out (Formalism.UG.Tj ℂ a (Formalism.UG.Ov E w) ϖ j c.out), fun g => ?_,
    fun V _ _ ρ x => ?_⟩
  · rw [Finsupp.finset_sum_apply]
    refine R.sum_mem fun c _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact hR _
    · exact R.zero_mem
  · rw [opOf_eq, map_sum, GlobalTheory.LFun.heckeVec, finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
    · simp only [Finsupp.linearCombination_single]
    · intro c hc
      simp only [Function.mem_support] at hc
      simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
      exact fun h0 => hc (by simp [h0])
private theorem heckeVec_Ta {ϖ : w.adicCompletion E} {c : GL (Fin a) (w.adicCompletion E)}
    (hc : (c : Matrix (Fin a) (Fin a) (w.adicCompletion E)) = ϖ • 1)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin a) (w.adicCompletion E)) V) {x : V}
    (hx : x ∈ GlobalTheory.PRep.fixed ρ (GlobalTheory.LFun.KGL w a)) :
    GlobalTheory.LFun.heckeVec ρ (GlobalTheory.LFun.KGL w a) (Formalism.UG.Tj ℂ a (Formalism.UG.Ov E w) ϖ a) x = ρ c x := by
  classical
  have hD : Formalism.UG.diagJ a ϖ a = (c : Matrix (Fin a) (Fin a) (w.adicCompletion E)) := by
    rw [hc]
    ext i j
    by_cases h : i = j
    · subst h
      simp [Formalism.UG.diagJ]
    · simp [Formalism.UG.diagJ, Matrix.diagonal_apply, Matrix.one_apply, h]
  have hiff : ∀ g : GL (Fin a) (w.adicCompletion E),
      (∃ x ∈ Formalism.UG.GLint (Fin a) (Formalism.UG.Ov E w), ∃ y ∈ Formalism.UG.GLint (Fin a) (Formalism.UG.Ov E w),
        (g : Matrix (Fin a) (Fin a) (w.adicCompletion E)) =
          (x : Matrix (Fin a) (Fin a) (w.adicCompletion E)) * Formalism.UG.diagJ a ϖ a *
            (y : Matrix (Fin a) (Fin a) (w.adicCompletion E))) ↔ c⁻¹ * g ∈ GlobalTheory.LFun.KGL w a := by
    intro g
    constructor
    · rintro ⟨x, hx', y, hy, e⟩
      have hg : g = c * (x * y) := Units.ext (by
        rw [Units.val_mul, Units.val_mul, e, hD, hc]
        simp [Matrix.smul_mul, Matrix.mul_smul])
      rw [hg, inv_mul_cancel_left]
      exact (GlobalTheory.LFun.KGL w a).mul_mem hx' hy
    · intro hk
      obtain ⟨k, rfl⟩ : ∃ k, g = c * k := ⟨c⁻¹ * g, by group⟩
      rw [inv_mul_cancel_left] at hk
      refine ⟨k, hk, 1, one_mem _, ?_⟩
      rw [Units.val_mul, hD, hc]
      simp [Matrix.smul_mul, Matrix.mul_smul]
  have key : ∀ g, Formalism.UG.Tj ℂ a (Formalism.UG.Ov E w) ϖ a g = if c⁻¹ * g ∈ GlobalTheory.LFun.KGL w a then 1 else 0 := by
    intro g
    simp only [Formalism.UG.Tj, Set.indicator_apply, Set.mem_setOf_eq, hiff g]
    by_cases h : c⁻¹ * g ∈ GlobalTheory.LFun.KGL w a
    · simp [h]
    · simp [h]
  rw [GlobalTheory.LFun.heckeVec, finsum_eq_single _ (c : GL (Fin a) (w.adicCompletion E) ⧸ GlobalTheory.LFun.KGL w a)]
  · have hk : c⁻¹ * (c : GL (Fin a) (w.adicCompletion E) ⧸ GlobalTheory.LFun.KGL w a).out ∈ GlobalTheory.LFun.KGL w a :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    rw [key, if_pos hk, one_smul]
    have e : (c : GL (Fin a) (w.adicCompletion E) ⧸ GlobalTheory.LFun.KGL w a).out =
        c * (c⁻¹ * (c : GL (Fin a) (w.adicCompletion E) ⧸ GlobalTheory.LFun.KGL w a).out) := by group
    calc ρ (c : GL (Fin a) (w.adicCompletion E) ⧸ GlobalTheory.LFun.KGL w a).out x
        = ρ (c * (c⁻¹ * (c : GL (Fin a) (w.adicCompletion E) ⧸ GlobalTheory.LFun.KGL w a).out)) x := by rw [← e]
      _ = ρ c x := by rw [map_mul, Module.End.mul_apply, GlobalTheory.LGrp.mem_fixed.1 hx _ hk]
  · intro C hC
    rw [key, if_neg, zero_smul]
    intro hk
    exact hC ((QuotientGroup.out_eq' C).symm.trans (QuotientGroup.eq.2 hk).symm)
private theorem algSat_eq (q : ℕ) (B : Multiset ℂˣ) :
    UpperTheory.V.Af.algSat a q B = (B.map fun b : ℂˣ => (b : ℂ)).map ((((q : ℝ) ^ (((a : ℝ) - 1) / 2) : ℝ) : ℂ) * ·) := by
  simp [UpperTheory.V.Af.algSat, Multiset.map_map, Function.comp_def]
private theorem cR_pow {q a j : ℕ} (hq : q ≠ 0) :
    ((((q : ℝ) ^ (((a : ℝ) - 1) / 2) : ℝ) : ℂ)) ^ j =
      (q : ℂ) ^ (j.choose 2) * (q : ℂ) ^ (((j : ℂ) * ((a : ℂ) - j)) / 2) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have e1 : (((j : ℂ) * ((a : ℂ) - j)) / 2) = (((j : ℝ) * ((a : ℝ) - j) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : (q : ℂ) ^ (((j : ℝ) * ((a : ℝ) - j) / 2 : ℝ) : ℂ) =
      (((q : ℝ) ^ ((j : ℝ) * ((a : ℝ) - j) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hp.le]
    simp
  have e3 : ((q : ℝ) ^ (((a : ℝ) - 1) / 2)) ^ j =
      (q : ℝ) ^ j.choose 2 * (q : ℝ) ^ ((j : ℝ) * ((a : ℝ) - j) / 2) := by
    rw [← Real.rpow_natCast _ j, ← Real.rpow_natCast (q : ℝ) (j.choose 2), ← Real.rpow_mul hp.le, ← Real.rpow_add hp,
      Nat.cast_choose_two ℝ j]
    congr 1
    ring
  rw [e1, e2]
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) e3
private theorem sat_ops (R : Subring ℂ) :
    ∃ (u : Fin (a + 1) → GL (Fin a) (w.adicCompletion E) →₀ ℂ) (c : GL (Fin a) (w.adicCompletion E)),
      (∀ j g, u j g ∈ R) ∧
      ∀ (σ : SmIrr (GL (Fin a) (w.adicCompletion E))) (B : Multiset ℂˣ), GlobalTheory.LFun.HasSatGL w σ.ρ B →
        ∀ v ∈ GlobalTheory.PRep.fixed σ.ρ (GlobalTheory.LFun.KGL w a),
          (∀ j : Fin (a + 1), opOf σ.ρ (u j) v = (UpperTheory.V.Af.algSat a (normV w) B).esymm j • v) ∧
          σ.ρ c v = ((((normV w : ℕ) : ℂ) ^ a.choose 2)⁻¹ * (UpperTheory.V.Af.algSat a (normV w) B).esymm a) • v := by
  obtain ⟨ϖ, hϖ⟩ := GlobalTheory.LFun.exists_isUnifV w
  have h0 : ϖ ≠ 0 := fun h => by simp [Formalism.UG.IsUnifV, h] at hϖ
  have hq : normV w ≠ 0 := normV_eq w ▸ GlobalTheory.LFun.qV_ne_zero w
  have hqC : ((normV w : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq
  choose f hfR hf using fun j : ℕ => exists_Tj_op w a R hϖ j
  let c : GL (Fin a) (w.adicCompletion E) := Units.map (Matrix.scalar (Fin a)).toMonoidHom (Units.mk0 ϖ h0)
  have hc : (c : Matrix (Fin a) (Fin a) (w.adicCompletion E)) = ϖ • 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [c]
    · simp [c, Matrix.one_apply, h]
  refine ⟨fun j => (((normV w : ℕ) : ℂ) ^ ((j : ℕ).choose 2)) • f j, c, fun j g => ?_, fun σ B hB v hv => ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul]
    exact R.mul_mem (R.pow_mem (natCast_mem R _) _) (hfR j g)
  have key : ∀ j ≤ a, GlobalTheory.LFun.heckeVec σ.ρ (GlobalTheory.LFun.KGL w a) (Formalism.UG.Tj ℂ a (Formalism.UG.Ov E w) ϖ j) v =
      GlobalTheory.LFun.satEig (normV w) a B j • v := by
    intro j hj
    by_cases hv0 : v = 0
    · subst hv0
      rw [← hf j, opOf_zero, smul_zero]
    · have := (hB.2 v hv hv0).2.2.2 ϖ hϖ j hj
      rwa [← normV_eq w] at this
  have es : ∀ j, (UpperTheory.V.Af.algSat a (normV w) B).esymm j =
      ((normV w : ℕ) : ℂ) ^ (j.choose 2) * GlobalTheory.LFun.satEig (normV w) a B j := by
    intro j
    rw [algSat_eq, esymm_scale, cR_pow hq, GlobalTheory.LFun.satEig, mul_assoc]
  refine ⟨fun j => ?_, ?_⟩
  · rw [opOf_smul, hf, key j (Nat.lt_succ_iff.1 j.2), smul_smul, es]
  · rw [← heckeVec_Ta w a hc σ.ρ hv, key a le_rfl, es, inv_mul_cancel_left₀ (pow_ne_zero _ hqC)]
end Local
end UpperTheory.Cb.SphericalHeckeOperators₂
end
open UpperTheory.Cb.SphericalHeckeOperators₂
end

set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.CuspRep GlobalTheory.PRep
open UpperTheory.Cb.SphericalHeckeOperators₂
namespace UpperTheory.Cb
theorem _root_.solution :
    SphOps := by
  classical
  intro E _ _ w a
  refine ⟨fun σ h => GlobalTheory.SatInd.exists_hasSatGL_of_isIrreducible σ.smooth σ.irred h, fun n => ?_⟩
  have hq : normV w ≠ 0 := normV_eq w ▸ GlobalTheory.LFun.qV_ne_zero w
  have hqC : ((normV w : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨u, c, hu, hS⟩ := sat_ops w a (Rq (normV w) hq)
  have hcard : ∀ B : Multiset ℂˣ, ∀ σ : SmIrr (GL (Fin a) (w.adicCompletion E)), GlobalTheory.LFun.HasSatGL w σ.ρ B →
      Multiset.card (UpperTheory.V.Af.algSat a (normV w) B) = a := fun B σ hB => by
    simpa [UpperTheory.V.Af.algSat] using hB.card
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    have hm : 1 ≤ m := by omega
    have hQ : ((normV w : ℕ) : ℂ) ^ a.choose 2 ≠ 0 := pow_ne_zero _ hqC
    have hQR : (((normV w : ℕ) : ℂ) ^ a.choose 2)⁻¹ ∈ Rq (normV w) hq := ⟨1, a.choose 2, by simp⟩
    obtain ⟨F, h1, h2⟩ := pow_op (Rq (normV w) hq) a m hm
      (fun j => (((normV w : ℕ) : ℂ) ^ a.choose 2)⁻¹ • cv (u (Fin.rev j)) (Finsupp.single c⁻¹ 1))
      (fun j g => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        refine (Rq (normV w) hq).mul_mem hQR (cv_mem _ (hu _) (fun x => ?_) g)
        rw [Finsupp.single_apply]
        split_ifs
        · exact (Rq (normV w) hq).one_mem
        · exact (Rq (normV w) hq).zero_mem)
    refine ⟨F, h1, fun σ B hB v hv => ?_⟩
    obtain ⟨he, hc⟩ := hS σ B hB v hv
    set s := UpperTheory.V.Af.algSat a (normV w) B with hs
    have hsc : Multiset.card s = a := hcard B σ hB
    have hnz : ∀ x ∈ s, x ≠ 0 := by
      intro x hx
      rw [hs, algSat_eq, Multiset.map_map] at hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos ?_ _).ne') α.ne_zero
      exact_mod_cast Nat.pos_of_ne_zero hq
    have hprod : s.prod = s.esymm a := by
      have := esymm_inv s hnz 0 (Nat.zero_le _)
      rwa [esymm_zero, one_mul, Nat.sub_zero, hsc] at this
    have hZ : s.esymm a ≠ 0 := hprod ▸ Multiset.prod_ne_zero fun h0 => hnz 0 h0 rfl
    have hinv : σ.ρ c⁻¹ v = (((normV w : ℕ) : ℂ) ^ a.choose 2 * (s.esymm a)⁻¹) • v := by
      have e : σ.ρ c⁻¹ (σ.ρ c v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [hc, map_smul] at e
      calc σ.ρ c⁻¹ v = (((normV w : ℕ) : ℂ) ^ a.choose 2 * (s.esymm a)⁻¹) •
            ((((normV w : ℕ) : ℂ) ^ a.choose 2)⁻¹ * s.esymm a) • σ.ρ c⁻¹ v := by
            rw [smul_smul]
            have : ((normV w : ℕ) : ℂ) ^ a.choose 2 * (s.esymm a)⁻¹ *
                ((((normV w : ℕ) : ℂ) ^ a.choose 2)⁻¹ * s.esymm a) = 1 := by
              field_simp
            rw [this, one_smul]
        _ = _ := by rw [e]
    have hres := h2 σ.V σ.ρ v (s.map (·⁻¹)) (by simpa using hsc) (fun j => ?_)
    · rw [hres, Multiset.map_map]
      congr 2
      refine Multiset.map_congr rfl fun x _ => ?_
      simp [zpow_neg]
    · have hj : (j : ℕ) ≤ Multiset.card s := by
        rw [hsc]
        exact Nat.lt_succ_iff.1 j.2
      have e := esymm_inv s hnz j hj
      have hrev : ((Fin.rev j : Fin (a + 1)) : ℕ) = Multiset.card s - j := by
        rw [Fin.val_rev, hsc]
        omega
      rw [opOf_smul, opOf_cv, opOf_single, one_smul, hinv, opOf_vsmul, he, hrev, ← e, hprod, smul_smul, smul_smul]
      congr 1
      field_simp
  · refine ⟨Finsupp.single 1 (a : ℂ), fun g => ?_, fun σ B hB v _ => ?_⟩
    · have : (Finsupp.single (1 : GL (Fin a) (w.adicCompletion E)) (a : ℂ)) g ∈ Rq (normV w) hq := by
        rw [Finsupp.single_apply]
        split_ifs
        · exact natCast_mem _ a
        · exact (Rq (normV w) hq).zero_mem
      exact this
    · rw [opOf_single, map_one, Module.End.one_apply]
      have := hcard B σ hB
      simp [this]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.natAbs, by omega⟩
    have hm : 1 ≤ m := by omega
    obtain ⟨F, h1, h2⟩ := pow_op (Rq (normV w) hq) a m hm u hu
    refine ⟨F, h1, fun σ B hB v hv => ?_⟩
    rw [h2 σ.V σ.ρ v _ (hcard B σ hB) (hS σ B hB v hv).1]
    simp
end UpperTheory.Cb
