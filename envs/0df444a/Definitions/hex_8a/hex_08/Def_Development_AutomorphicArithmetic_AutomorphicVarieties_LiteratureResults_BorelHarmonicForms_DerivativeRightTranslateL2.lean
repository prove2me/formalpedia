-- Prove2me | Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:37:25.994426+00:00
-- url     : https://prove2.me/theorems/8a0851eb-211c-53a8-a241-fbbbd632528e
-- title:
--   Derivative Right Translate L2
-- statement:
--   Definitions and structural lemmas for Derivative Right Translate L2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/DerivativeRightTranslateL2.lean

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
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
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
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
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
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
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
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
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct ComplexOrder
namespace UpperTheory.V.Lit.Bor
section Lie
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable (E a) in

def ell : Lie E a →ₗ[ℝ] ℝ where
  toFun X := (∑ w : InfinitePlace E, ∑ i, (X i i w).re) / ((a : ℝ) * Fintype.card (InfinitePlace E))
  map_add' X Y := by simp [Finset.sum_add_distrib, add_div]
  map_smul' c X := by simp [← Finset.mul_sum, mul_div_assoc]
def trF (X Y : Matrix (Fin a) (Fin a) (Cinf E)) : ℝ := ∑ w : InfinitePlace E, ((X * Y).trace w).re
def IsFrame {n : ℕ} (e : Fin n → Herm E a) : Prop := ∀ X : Herm E a, X = ∑ j, trF (e j).1 X.1 • e j
def shift {A : Type} [Ring A] [Module ℝ A] (L : Lie E a →ₗ[ℝ] A) (r : ℝ) : Lie E a →ₗ[ℝ] A :=
  L + (r • ell E a).smulRight 1
omit [NumberField E] in

def cas {A : Type} [Ring A] [Module ℝ A] (L : Lie E a →ₗ[ℝ] A) {n : ℕ} (e : Fin n → Herm E a) : A :=
  ∑ j, (L (toL (e j).1) * L (toL (e j).1) - L (toL (Complex.I • (e j).1)) * L (toL (Complex.I • (e j).1)))
omit [NumberField E] in

def IsBasic {M : Type} [AddCommGroup M] [Module ℝ M] {q : ℕ} (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M) : Prop :=
  ∀ (X : Fin q → Herm E a) (i : Fin q), (X i).1 = 1 → ω X = 0
end Lie
section Form
variable {W : Type} [AddCommGroup W] [Module ℂ W]
structure IsPos (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (N : Submodule ℂ W) : Prop where
  herm : ∀ x y, H y x = starRingEnd ℂ (H x y)
  nonneg : ∀ x ∈ N, 0 ≤ (H x x).re
  definite : ∀ x ∈ N, H x x = 0 → x = 0
def cmp {d : ℕ} (i : Fin d) : W ⊗[ℂ] (Fin d → ℂ) →ₗ[ℂ] W :=
  (TensorProduct.rid ℂ W).toLinearMap ∘ₗ LinearMap.lTensor W (LinearMap.proj i)
@[simp] theorem cmp_tmul {d : ℕ} (i : Fin d) (φ : W) (v : Fin d → ℂ) : cmp i (φ ⊗ₜ[ℂ] v) = v i • φ := by simp [cmp]
def tens (d : ℕ) (N : Submodule ℂ W) : Submodule ℂ (W ⊗[ℂ] (Fin d → ℂ)) := ⨅ i, N.comap (cmp i)
def tform {d : ℕ} (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (G : Matrix (Fin d) (Fin d) ℂ) :
    W ⊗[ℂ] (Fin d → ℂ) →ₗ⋆[ℂ] W ⊗[ℂ] (Fin d → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, G i j • (H ∘ₛₗ cmp i).compl₂ (cmp j)
end Form
section Complex
variable {E : Type} [Field E] {a : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
  (L : Lie E a →ₗ[ℝ] Module.End ℂ M) {n : ℕ} (e : Fin n → Herm E a)
def del {q : ℕ} (ω : Herm E a [⋀^Fin (q + 1)]→ₗ[ℝ] M) : Herm E a [⋀^Fin q]→ₗ[ℝ] M :=
  ∑ j, ((L (toL (e j).1)).restrictScalars ℝ).compAlternatingMap (ω.curryLeft (e j))
def Coclosed : {q : ℕ} → (Herm E a [⋀^Fin q]→ₗ[ℝ] M) → Prop
  | 0, _ => True
  | _ + 1, ω => del L e ω = 0
def ip (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) {q : ℕ} (ω η : Herm E a [⋀^Fin q]→ₗ[ℝ] M) : ℂ :=
  ∑ I : Fin q → Fin n, H (ω fun i => e (I i)) (η fun i => e (I i))
def adj [NumberField E] (A B : Lie E a →ₗ[ℝ] Module.End ℂ M) (r : ℝ) : Lie E a →ₗ[ℝ] Module.End ℂ M := shift B (-r) - shift A r
end Complex
section Sm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def smA (Ξ : AlgRep E a) : Lie E a →ₗ[ℝ] Module.End ℂ (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ)) where
  toFun X := (lie E a X).rTensor _
  map_add' X Y := by simp only [map_add, LinearMap.rTensor_add]
  map_smul' c X := by
    rw [map_smul, RingHom.id_apply, ← algebraMap_smul ℂ c (lie E a X),
      ← algebraMap_smul ℂ c (LinearMap.rTensor _ _ : Module.End ℂ (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))), LinearMap.rTensor_smul]
def smB (Ξ : AlgRep E a) : Lie E a →ₗ[ℝ] Module.End ℂ (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ)) := smLie Ξ - smA Ξ
def smAdj (Ξ : AlgRep E a) (r : ℝ) : Lie E a →ₗ[ℝ] Module.End ℂ (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ)) := adj (smA Ξ) (smB Ξ) r
def piAdj (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ) : Lie E a →ₗ[ℝ] Module.End ℂ (π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) :=
  adj (M := π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) (lieA π Ξ) (lieB π Ξ) r
def incl (π : CuspSub E a) (Ξ : AlgRep E a) : (π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) →ₗ[ℂ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ)) := π.V.subtype.rTensor _
def inclCo (π : CuspSub E a) (Ξ : AlgRep E a) {q : ℕ} (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (π.V ⊗[ℂ] (Fin Ξ.d → ℂ))) :
    Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ)) := ((incl π Ξ).restrictScalars ℝ).compAlternatingMap ω
structure IsSq (r : ℝ) (φ : Sm E a) : Prop where
  left : ∀ γ g, φ.1 (ratGL E a γ * g) = φ.1 g
  level : IsOpen {k | act (.fin k) φ = φ}
  one : lie E a (oneL E a) φ = -(r : ℂ) • φ
  sq : ∀ l : List (Lie E a), IsSqIntMod ((l.map (lie E a)).prod φ)
variable (E a) in

def sqSub (r : ℝ) : Submodule ℂ (Sm E a) := Submodule.span ℂ {φ | IsSq r φ}
structure IsPet (r : ℝ) (H : Sm E a →ₗ⋆[ℂ] Sm E a →ₗ[ℂ] ℂ) : Prop where
  pos : IsPos H (sqSub E a r)
  skew : ∀ (X : Lie E a), ∀ φ ∈ sqSub E a r, ∀ ψ ∈ sqSub E a r,
    H (lie E a X φ) ψ + H φ (lie E a X ψ) = -((2 * r * ell E a X : ℝ) : ℂ) * H φ ψ
omit [IsTotallyComplex E] in

structure IsAdm (Ξ : AlgRep E a) (G : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ) : Prop where
  pos : G.PosDef
  adj : ∀ X : Matrix (Fin a) (Fin a) (Cinf E), (Ξ.dmat (toL X))ᴴ * G = G * Ξ.dmat (toL (star X))
omit [IsTotallyComplex E] in

def HasOne (Ξ : AlgRep E a) (r : ℝ) : Prop := Ξ.dmat (oneL E a) = (r : ℂ) • (1 : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ)
def IsTw (r : ℝ) (χ : HChar E) : Prop :=
  (∃ s : ℝ, χ.IsAbsPow s) ∧ ∀ (X : Lie E a) (φ : Sm E a),
    lie E a X (mulChi a χ φ) = mulChi a χ (lie E a X φ + ((r * ell E a X : ℝ) : ℂ) • φ)
structure IsHarm (U : Subgroup (GL (Fin a) (Af E))) (Ξ : AlgRep E a) (r : ℝ) {n : ℕ} (e : Fin n → Herm E a) {q : ℕ}
    (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))) : Prop where
  rel : IsRelCochain Ξ (IsCuspFn U Ξ) ω
  closed : dCo (smLie Ξ) ω = 0
  coclosed : Coclosed (smAdj Ξ r) e ω
omit [IsTotallyComplex E] in

def UnitsTriv [IsTotallyComplex E] (Ξ : AlgRep E a) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ u : (𝓞 E)ˣ,
    ratC Ξ (GeneralLinearGroup.scalar (Fin a) (Units.map (algebraMap (𝓞 E) E).toMonoidHom (u ^ N))) = 1
omit [NumberField E] [IsTotallyComplex E] in
variable (E) in

def emb : Cinf E →+* ((E →+* ℂ) → ℂ) := Pi.ringHom fun τ => coord τ
end Sm
structure IsHolRep {T : Type} {a d : ℕ} (R : GL (Fin a) (T → ℂ) →* Matrix (Fin d) (Fin d) ℂ)
    (D : Matrix (Fin a) (Fin a) (T → ℂ) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) : Prop where
  cont : ∀ i j, Continuous fun g => R g i j
  der : ∀ (c : ℝ → GL (Fin a) (T → ℂ)) (Z : Matrix (Fin a) (Fin a) (T → ℂ)), c 0 = 1 →
    (∀ i j t, HasDerivAt (fun s => (c s).val i j t) (Z i j t) 0) → ∀ i j, HasDerivAt (fun s => R (c s) i j) (D Z i j) 0
def EllFacts : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), (1 ≤ a → ell E a (oneL E a) = 1) ∧
    (∀ X Y : Matrix (Fin a) (Fin a) (Cinf E), ell E a (toL (X * Y - Y * X)) = 0) ∧
    (∀ (k : Kinf E a) (X : Matrix (Fin a) (Fin a) (Cinf E)), ell E a (toL (k.1 * X * star k.1)) = ell E a (toL X)) ∧
    ∀ (A : Type) [Ring A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (L : Lie E a →ₗ[ℝ] A) (r : ℝ), IsLieHom L → IsLieHom (shift L r)
def FrameEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∃ (n : ℕ) (e : Fin n → Herm E a), IsFrame e
def FrameAd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (N : Type) [AddCommGroup N] [Module ℝ N]
    (β : Herm E a →ₗ[ℝ] Herm E a →ₗ[ℝ] N) (k : Kinf E a), ∑ j, β (adHerm k (e j)) (adHerm k (e j)) = ∑ j, β (e j) (e j)
def FrameBr : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (N : Type) [AddCommGroup N] [Module ℝ N],
    (∀ (β : Herm E a →ₗ[ℝ] Herm E a →ₗ[ℝ] N) (Z : Matrix (Fin a) (Fin a) (Cinf E)) (hZ : star Z = -Z),
      ∑ j, β (brH Z hZ (e j)) (e j) + ∑ j, β (e j) (brH Z hZ (e j)) = 0) ∧
    ∀ (β : Matrix (Fin a) (Fin a) (Cinf E) →ₗ[ℝ] Herm E a →ₗ[ℝ] N) (X : Herm E a)
      (h : ∀ j, star (Complex.I • (e j).1) = -(Complex.I • (e j).1)),
      ∑ j, β (X.1 * (e j).1 - (e j).1 * X.1) (e j) = -∑ j, β (Complex.I • (e j).1) (brH _ (h j) X)
def CasComm : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (A : Type) [Ring A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (L : Lie E a →ₗ[ℝ] A), IsLieHom L → ∀ X, Commute (cas L e) (L X)
def CasPi : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (π : CuspSub E a) (r : ℝ), ∃ c : ℂ, ∀ φ ∈ π.V, cas (shift (lie E a) r) e φ = c • φ
def CasXi : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (Ξ : AlgRep E a) (r : ℝ), ∃ c : ℂ, cas (shift Ξ.dmat r) e = c • (1 : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ)
def CasTens : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ), ∃ c : ℂ, ∀ m,
    (cas (A := Module.End ℂ (π.V ⊗[ℂ] (Fin Ξ.d → ℂ))) (shift (lieB π Ξ) (-r)) e - cas (A := Module.End ℂ (π.V ⊗[ℂ] (Fin Ξ.d → ℂ))) (shift (lieA π Ξ) r) e) m = c • m
def KugaZero : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a) (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (A B : Lie E a →ₗ[ℝ] Module.End ℂ M), (∀ X Y, Commute (A X) (B Y)) →
    ∀ ω : Herm E a [⋀^Fin 0]→ₗ[ℝ] M, InfEq (A + B) ω → ∀ X, del (B - A) e (dCo (A + B) ω) X = (cas B e - cas A e) (ω X)
def KugaSucc : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (A B : Lie E a →ₗ[ℝ] Module.End ℂ M), IsLieHom A → IsLieHom B →
    (∀ X Y, Commute (A X) (B Y)) → ∀ (q : ℕ) (ω : Herm E a [⋀^Fin (q + 1)]→ₗ[ℝ] M), InfEq (A + B) ω → ∀ X,
      dCo (A + B) (del (B - A) e ω) X + del (B - A) e (dCo (A + B) ω) X = (cas B e - cas A e) (ω X)
def DelCochain : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (κ : Kinf E a → Module.End ℂ M) (L : Lie E a →ₗ[ℝ] Module.End ℂ M),
    (∀ (k : Kinf E a) (X : Herm E a), κ k * L (toL X.1) = L (toL (adHerm k X).1) * κ k) →
    ∀ (q : ℕ) (ω : Herm E a [⋀^Fin (q + 1)]→ₗ[ℝ] M), IsCochain κ ω → IsCochain κ (del L e ω)
def IpAdj : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a) (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (L L' : Lie E a →ₗ[ℝ] Module.End ℂ M) (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (N : Submodule ℂ M),
    (∀ X : Herm E a, ∀ x ∈ N, ∀ y ∈ N, H x (L (toL X.1) y) = H (L' (toL X.1) x) y) →
    ∀ (q : ℕ) (ω : Herm E a [⋀^Fin (q + 1)]→ₗ[ℝ] M) (η : Herm E a [⋀^Fin q]→ₗ[ℝ] M), (∀ X, ω X ∈ N) → (∀ X, η X ∈ N) →
      ip e H ω (dCo L η) = ((q : ℂ) + 1) * ip e H (del L' e ω) η
def IpDef : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (N : Submodule ℂ M), IsPos H N → ∀ q : ℕ,
    (∀ ω η : Herm E a [⋀^Fin q]→ₗ[ℝ] M, ip e H η ω = starRingEnd ℂ (ip e H ω η)) ∧
    ∀ ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M, (∀ X, ω X ∈ N) → 0 ≤ (ip e H ω ω).re ∧ (ip e H ω ω = 0 → ω = 0)
def CasZero : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (κ : Kinf E a → Module.End ℂ M) (A B : Lie E a →ₗ[ℝ] Module.End ℂ M),
    IsLieHom A → IsLieHom B → (∀ X Y, Commute (A X) (B Y)) →
    (∀ (k : Kinf E a) (X : Herm E a), κ k * (B - A) (toL X.1) = (B - A) (toL (adHerm k X).1) * κ k) →
    (∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M), IsCochain κ ω → InfEq (A + B) ω) →
    ∀ c : ℂ, (∀ m, (cas B e - cas A e) m = c • m) → HasCohomology κ (A + B) → c = 0
def AbsHarm : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (A B : Lie E a →ₗ[ℝ] Module.End ℂ M),
    IsLieHom A → IsLieHom B → (∀ X Y, Commute (A X) (B Y)) → cas B e = cas A e →
    ∀ H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ, IsPos H ⊤ → (∀ (X : Herm E a) x y, H x ((A + B) (toL X.1) y) = H ((B - A) (toL X.1) x) y) →
    ∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M), InfEq (A + B) ω → dCo (A + B) ω = 0 ∧ Coclosed (B - A) e ω
def HolExt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (f : GL (Fin a) (Cinf E) → ℂ), f ∈ regFun E a → ∃ Φ : (Fin a → Fin a → (E →+* ℂ) → ℂ) → ℂ,
    DifferentiableOn ℂ Φ {x | IsUnit (Matrix.of x)} ∧ ∀ y : GL (Fin a) (Cinf E), Φ (fun i j => emb E (y.val i j)) = f y
def ExpGenPi : Prop :=
  ∀ (T : Type) [Fintype T] (a : ℕ) (H : Submonoid (GL (Fin a) (T → ℂ))),
    (∀ (X : Matrix (Fin a) (Fin a) (T → ℂ)) (y : GL (Fin a) (T → ℂ)), y.val = NormedSpace.exp X → y ∈ H) → ∀ y, y ∈ H
def HolIdExp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Φ : (Fin a → Fin a → (E →+* ℂ) → ℂ) → ℂ), DifferentiableOn ℂ Φ {x | IsUnit (Matrix.of x)} →
    (∀ y : GL (Fin a) (Cinf E), Φ (fun i j => emb E (y.val i j)) = 0) →
    ∀ X : Matrix (Fin a) (Fin a) ((E →+* ℂ) → ℂ), Φ (fun i j => NormedSpace.exp X i j) = 0
def HolId : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Φ : (Fin a → Fin a → (E →+* ℂ) → ℂ) → ℂ), DifferentiableOn ℂ Φ {x | IsUnit (Matrix.of x)} →
    (∀ y : GL (Fin a) (Cinf E), Φ (fun i j => emb E (y.val i j)) = 0) →
    ∀ g : GL (Fin a) ((E →+* ℂ) → ℂ), Φ (fun i j => g.val i j) = 0
def CxGrp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a), ∃ (R : GL (Fin a) ((E →+* ℂ) → ℂ) →* Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ)
    (Φ : Fin Ξ.d → Fin Ξ.d → (Fin a → Fin a → (E →+* ℂ) → ℂ) → ℂ),
    (∀ k l, DifferentiableOn ℂ (Φ k l) {x | IsUnit (Matrix.of x)}) ∧ (∀ g k l, R g k l = Φ k l (fun i j => g.val i j)) ∧
    ∀ y, R (GeneralLinearGroup.map (emb E) y) = Ξ.mat y
def CxExt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a), ∃ (R : GL (Fin a) ((E →+* ℂ) → ℂ) →* Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ)
    (D : Matrix (Fin a) (Fin a) ((E →+* ℂ) → ℂ) →ₗ[ℂ] Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ), IsHolRep R D ∧
    ∀ X : Matrix (Fin a) (Fin a) (Cinf E), D (X.map (emb E)) = Ξ.dmat (toL X)
def AvgPos : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (d : ℕ)
    (ρ : K →* Matrix (Fin d) (Fin d) ℂ), (∀ i j, Continuous fun k => ρ k i j) →
    ∃ G : Matrix (Fin d) (Fin d) ℂ, G.PosDef ∧ ∀ k, (ρ k)ᴴ * G * ρ k = G
def AdmAbs : Prop :=
  ∀ (T : Type) [Fintype T] (a d : ℕ) (R : GL (Fin a) (T → ℂ) →* Matrix (Fin d) (Fin d) ℂ)
    (D : Matrix (Fin a) (Fin a) (T → ℂ) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ), IsHolRep R D →
    ∃ G : Matrix (Fin d) (Fin d) ℂ, G.PosDef ∧ ∀ Z, (D Z)ᴴ * G = G * D (star Z)
def AdmEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a), ∃ G, IsAdm Ξ G
def XiSchur : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a), IsLieHom Ξ.dmat ∧
    ∀ P : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ, (∀ X, Commute P (Ξ.dmat X)) → ∃ c : ℂ, P = c • (1 : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ)
def OneReal : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a), ∃ r, HasOne Ξ r
def AInv : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a) (c : ℂ), lie E a (oneL E a) φ = c • φ → ∀ (t : ℝ) g,
    φ.1 (GlobalTheory.UnitaryBC.splitCentre E a t * g) = Complex.exp (c * t) * φ.1 g
def TwEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ r : ℝ, ∃ χ : HChar E, IsTw (a := a) r χ
def SqUniq : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (r : ℝ) (χ : HChar E), IsTw (a := a) r χ → ∀ φ : Sm E a, lie E a (oneL E a) φ = -(r : ℂ) • φ →
    IsSqIntMod φ → GlobalTheory.UnitaryBC.IsSqInt (mulChi a χ φ).1
def SqLie : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (r : ℝ), (∀ (X : Lie E a) (φ : Sm E a), IsSq r φ → IsSq r (lie E a X φ)) ∧
  ∀ (X : Lie E a), ∀ φ ∈ sqSub E a r, lie E a X φ ∈ sqSub E a r
def DerivativeRightTranslateL2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [LocallyCompactSpace G] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] (φ ψ : G → ℂ)
    (hφ : GlobalTheory.AutomorphicL2Unitary.MemL2Quotient Γ μ φ) (hψ : GlobalTheory.AutomorphicL2Unitary.MemL2Quotient Γ μ ψ) (c : ℝ → G), Continuous ψ → Continuous c → c 0 = 1 →
    (∀ s t, c (s + t) = c s * c t) → (∀ g, HasDerivAt (fun t => φ (g * c t)) (ψ g) 0) →
    HasDerivAt (fun s => GlobalTheory.AutomorphicL2Unitary.R Γ μ (c s) hφ.toL2) hψ.toL2 0
def OneParam : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Lie E a), ∃ c : ℝ → GL (Fin a) (Cinf E), c 0 = 1 ∧ (∀ s t, c (s + t) = c s * c t) ∧
    Continuous (fun t => infGL E a (c t)) ∧ HasDerivAt (fun t => toL (c t).val) X 0 ∧
    ∀ t : ℝ, (c t).val = NormedSpace.exp (t • Matrix.of X)
open scoped GlobalTheory.CuspRep.CuspidalL2GL in

def SkewLieActionL2 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (μ : Measure (GA E a)) [μ.IsHaarMeasure] (X : Lie E a) (φ ψ : Sm E a),
    IsOpen {k | act (.fin k) φ = φ} → IsOpen {k | act (.fin k) ψ = ψ} →
    ∀ (h1 : GlobalTheory.AutomorphicL2Unitary.MemL2Quotient (GlobalTheory.UnitaryBC.latticeGL E a) μ φ.1) (h2 : GlobalTheory.AutomorphicL2Unitary.MemL2Quotient (GlobalTheory.UnitaryBC.latticeGL E a) μ ψ.1)
      (h3 : GlobalTheory.AutomorphicL2Unitary.MemL2Quotient (GlobalTheory.UnitaryBC.latticeGL E a) μ (lie E a X φ).1)
      (h4 : GlobalTheory.AutomorphicL2Unitary.MemL2Quotient (GlobalTheory.UnitaryBC.latticeGL E a) μ (lie E a X ψ).1),
      inner ℂ h3.toL2 h2.toL2 + inner ℂ h1.toL2 h4.toL2 = 0
open scoped GlobalTheory.CuspRep.CuspidalL2GL in

def SqMem : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (μ : Measure (GA E a)) [μ.IsHaarMeasure] (r : ℝ) (χ : HChar E), IsTw (a := a) r χ →
    ∀ φ ∈ sqSub E a r, IsOpen {k | act (.fin k) (mulChi a χ φ) = mulChi a χ φ} ∧
      GlobalTheory.AutomorphicL2Unitary.MemL2Quotient (GlobalTheory.UnitaryBC.latticeGL E a) μ (mulChi a χ φ).1
def PetEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ r : ℝ, ∃ H, IsPet (E := E) (a := a) r H
def CuspSq : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (π : CuspSub E a) (r : ℝ), (∀ φ ∈ π.V, lie E a (oneL E a) φ = -(r : ℂ) • φ) → ∀ φ ∈ π.V, IsSq r φ
def TformPos : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (d : ℕ) (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (N : Submodule ℂ W)
    (G : Matrix (Fin d) (Fin d) ℂ), IsPos H N → G.PosDef → IsPos (tform H G) (tens d N)
def TformAdj : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (d : ℕ) (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (N : Submodule ℂ W)
    (G P Q : Matrix (Fin d) (Fin d) ℂ) (S T : Module.End ℂ W),
    (Pᴴ * G = G * Q → ∀ x y, tform H G x ((Matrix.toLin' Q).lTensor W y) = tform H G ((Matrix.toLin' P).lTensor W x) y) ∧
    ((∀ φ ∈ N, ∀ ψ ∈ N, H φ (S ψ) = H (T φ) ψ) → ∀ x ∈ tens d N, ∀ y ∈ tens d N,
      tform H G x (S.rTensor _ y) = tform H G (T.rTensor _ x) y)
def SmForm : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (r : ℝ) (H : Sm E a →ₗ⋆[ℂ] Sm E a →ₗ[ℂ] ℂ) (G : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ), IsPet r H → IsAdm Ξ G →
    ∀ X : Herm E a, ∀ x ∈ tens Ξ.d (sqSub E a r), ∀ y ∈ tens Ξ.d (sqSub E a r),
      tform H G x (smLie Ξ (toL X.1) y) = tform H G (smAdj Ξ r (toL X.1) x) y
def OneEig : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ), HasOne Ξ r → IsCohFor π Ξ →
    ∀ φ ∈ π.V, lie E a (oneL E a) φ = -(r : ℂ) • φ
def InclFacts : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ), Function.Injective (incl π Ξ) ∧
    (∀ i m, cmp i (incl π Ξ m) = (cmp i m).1) ∧ (∀ k m, incl π Ξ (tensorK π Ξ k m) = smK Ξ k (incl π Ξ m)) ∧
    (∀ X m, incl π Ξ (tensorLie π Ξ X m) = smLie Ξ X (incl π Ξ m)) ∧
    ∀ X m, incl π Ξ (piAdj π Ξ r X m) = smAdj Ξ r X (incl π Ξ m)
def PiForm : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ), (∀ φ ∈ π.V, lie E a (oneL E a) φ = -(r : ℂ) • φ) →
    ∃ H : (π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) →ₗ⋆[ℂ] (π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) →ₗ[ℂ] ℂ, IsPos H ⊤ ∧
      ∀ (X : Herm E a) x y, H x (tensorLie π Ξ (toL X.1) y) = H (piAdj π Ξ r (toL X.1) x) y
def PiHarm : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ), HasOne Ξ r → IsCohFor π Ξ →
    ∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (π.V ⊗[ℂ] (Fin Ξ.d → ℂ))), IsCochain (tensorK π Ξ) ω →
      dCo (tensorLie π Ξ) ω = 0 ∧ Coclosed (piAdj π Ξ r) e ω
def BasicEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (κ : Kinf E a → Module.End ℂ M) (L : Lie E a →ₗ[ℝ] Module.End ℂ M), HasCohomology κ L →
    ∃ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M), ω ≠ 0 ∧ IsCochain κ ω ∧ IsBasic ω
def AvgProj : Prop :=
  ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (U : Subgroup G), IsCompact (U : Set G) → (∀ v, IsOpen {g | ρ g v = v}) →
    ∃ p : Module.End ℂ V, (∀ v, ∀ u ∈ U, ρ u (p v) = p v) ∧ (∀ v, (∀ u ∈ U, ρ u v = v) → p v = v) ∧
      ∀ T : Module.End ℂ V, (∀ u ∈ U, Commute T (ρ u)) → Commute T p
def LevelOp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))), IsCompact (U : Set (GL (Fin a) (Af E))) → ∀ π : CuspSub E a, HasFixed π.finPart U →
    ∀ φ : π.V, φ ≠ 0 → ∃ T : Module.End ℂ π.V, T φ ≠ 0 ∧ (∀ k, Commute T (π.op (.cpt k))) ∧
      ∀ ψ, ∀ u ∈ U, π.op (.fin u) (T ψ) = T ψ
def LevelCo : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))), IsCompact (U : Set (GL (Fin a) (Af E))) →
    ∀ (π : CuspSub E a) (Ξ : AlgRep E a), IsCohFor π Ξ → HasFixed π.finPart U →
    ∃ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (π.V ⊗[ℂ] (Fin Ξ.d → ℂ))), ω ≠ 0 ∧ IsCochain (tensorK π Ξ) ω ∧ IsBasic ω ∧
      ∀ X i, ∀ u ∈ U, π.op (.fin u) (cmp i (ω X)) = cmp i (ω X)
def HarmEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (U : Subgroup (GL (Fin a) (Af E))), IsCompact (U : Set (GL (Fin a) (Af E))) →
    ∀ (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ), HasOne Ξ r → IsCohFor π Ξ → HasFixed π.finPart U →
    ∃ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))), ω ≠ 0 ∧ IsHarm U Ξ r e ω ∧ ∀ X, ω X ∈ tens Ξ.d π.V
def CentreLie : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (κ : Kinf E a → Module.End ℂ M) (L : Lie E a →ₗ[ℝ] Module.End ℂ M),
    (∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M), IsCochain κ ω → dCo L ω = 0 ∧ InfEq L ω) →
    ∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M), IsCochain κ ω → ∀ (z : Cinf E) X, L (toL (Matrix.scalar (Fin a) z)) (ω X) = 0
def Flow : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (m : (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))) (X : Matrix (Fin a) (Fin a) (Cinf E)) (y : GL (Fin a) (Cinf E)),
    y.val = NormedSpace.exp X → smLie Ξ (toL X) m = 0 → ∀ g,
      Ξ.mat y *ᵥ (fun i => (cmp i m).1 (g * infGL E a y)) = fun i => (cmp i m).1 g
def UnitPow : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) →
    ∃ N : ℕ, 0 < N ∧ ∀ u : (𝓞 E)ˣ, GeneralLinearGroup.map (algebraMap E (Af E))
      (GeneralLinearGroup.scalar (Fin a) (Units.map (algebraMap (𝓞 E) E).toMonoidHom (u ^ N))) ∈ U
def UnitAbs : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) → ∀ (Ξ : AlgRep E a) (m : (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))), m ≠ 0 →
    (∀ i γ g, (cmp i m).1 (ratGL E a γ * g) = (cmp i m).1 g) → (∀ i, ∀ u ∈ U, act (.fin u) (cmp i m) = cmp i m) →
    (∀ z : Cinf E, smLie Ξ (toL (Matrix.scalar (Fin a) z)) m = 0) → UnitsTriv Ξ
def UnitTriv : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) →
    IsCompact (U : Set (GL (Fin a) (Af E))) → ∀ (π : CuspSub E a) (Ξ : AlgRep E a), IsCohFor π Ξ → HasFixed π.finPart U →
    UnitsTriv Ξ
def SmallLev : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) →
    IsCompact (U : Set (GL (Fin a) (Af E))) → ∃ U' ≤ U, IsOpen (U' : Set (GL (Fin a) (Af E))) ∧
      IsCompact (U' : Set (GL (Fin a) (Af E))) ∧ ∀ (γ : GL (Fin a) E) (g : GL (Fin a) (Af E)),
        g⁻¹ * GeneralLinearGroup.map (algebraMap E (Af E)) γ * g ∈ U' → IsOfFinOrder γ → γ = 1
def Orth : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) →
    ∀ (Ξ : AlgRep E a) (r : ℝ), HasOne Ξ r → ∀ (q : ℕ) (η : Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))),
      IsRelCochain Ξ (IsCuspFn U Ξ) η → IsHarm U Ξ r e (dCo (smLie Ξ) η) → dCo (smLie Ξ) η = 0
def HarmLin : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (n : ℕ) (e : Fin n → Herm E a) (U : Subgroup (GL (Fin a) (Af E))) (Ξ : AlgRep E a) (r : ℝ) (q : ℕ),
    (∀ (s : ℕ) (ω : Fin s → Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))) (c : Fin s → ℂ), (∀ i, IsHarm U Ξ r e (ω i)) →
      IsHarm U Ξ r e (∑ i, c i • ω i)) ∧
    ∀ ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ)), (IsHarm U Ξ r e ω → IsRelCochain Ξ (IsLevelFn U Ξ) ω) ∧
      ∀ U' ≤ U, (IsHarm U Ξ r e ω → IsHarm U' Ξ r e ω) ∧
        (IsRelCochain Ξ (IsLevelFn U Ξ) ω → IsRelCochain Ξ (IsLevelFn U' Ξ) ω)
def NoExact : Prop :=
  BorelC → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (n : ℕ) (e : Fin n → Herm E a), IsFrame e → ∀ (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) →
    IsCompact (U : Set (GL (Fin a) (Af E))) → ∀ (Ξ : AlgRep E a) (r : ℝ), HasOne Ξ r → UnitsTriv Ξ →
    ∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))), IsHarm U Ξ r e ω → IsRelExact U Ξ ω → ω = 0
def IndepAbs : Prop :=
  ∀ (O W : Type) [AddCommGroup W] [Module ℂ W] (A : O → Module.End ℂ W) (s : ℕ) (V : Fin s → Submodule ℂ W)
    (h : ∀ i o, ∀ x ∈ V i, A o x ∈ V i), (∀ i, ∀ N ≤ V i, (∀ o, ∀ x ∈ N, A o x ∈ N) → N = ⊥ ∨ N = V i) →
    (∀ i j, i ≠ j → ¬ ∃ T : V i ≃ₗ[ℂ] V j, ∀ o x, T ((A o).restrict (h i o) x) = (A o).restrict (h j o) (T x)) →
    iSupIndep V
def Indep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (d q s : ℕ) (π : Fin s → CuspSub E a), (∀ i j, (π i).Iso (π j) → i = j) →
    ∀ ω : Fin s → Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin d → ℂ)), (∀ i, ω i ≠ 0) → (∀ i X, ω i X ∈ tens d (π i).V) →
      ∀ c : Fin s → ℂ, ∑ i, c i • ω i = 0 → c = 0
def Count : Prop :=
  ∀ (X : Type) (S : Finset X) (deg : X → ℕ) (κ : ℕ → Cardinal.{0}),
    (∀ (q s : ℕ) (f : Fin s → X), Function.Injective f → (∀ i, f i ∈ S ∧ deg (f i) = q) → (s : Cardinal) ≤ κ q) →
    (S.card : Cardinal) ≤ Cardinal.sum κ
end UpperTheory.V.Lit.Bor


