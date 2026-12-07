-- Prove2me | Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:40:04.907393+00:00
-- url     : https://prove2.me/theorems/b77b9a0f-1b02-5b69-b6eb-0e3ed7cd80a1
-- title:
--   Step Zero Twist Reference Tuple Eq Id
-- statement:
--   Definitions and structural lemmas for Step Zero Twist Reference Tuple Eq Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/StepZeroTwistReferenceTupleEqId.lean

import Mathlib
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_c3.hex_5e.Thm_Formalism_L2_Col_GSD_Sec_exists_smul
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_64.hex_d7.Thm_Formalism_L2_Col_glEquiv_toGLm
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_0a.hex_20.Thm_GlobalTheory_Mem_Base_fields_embC
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_e6.hex_b1.Thm_GlobalTheory_Mem_Col2_ColIn_twistPrimes_reference_tuple_eq_empty
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_bb.hex_03.Thm_GlobalTheory_Mem_Col2_PtExist_exists_isPtOf
import Theorems.hex_59.hex_82.Thm_GlobalTheory_Mem_Col2_PtExist_exists_isPtOf_cm
import Theorems.hex_29.hex_2f.Thm_GlobalTheory_Mem_Col2_levCong_lam_prinCong
import Theorems.hex_ed.hex_de.Thm_GlobalTheory_Mem_Col2_trFr_apply
import Theorems.hex_67.hex_13.Thm_GlobalTheory_Mem_Col2_valC_finiteDimensional
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_3e.hex_0e.Thm_GlobalTheory_Mem_ColAd_Near_change
import Theorems.hex_64.hex_25.Thm_GlobalTheory_Mem_ColAd_Near_exists_smul
import Theorems.hex_71.hex_e1.Thm_GlobalTheory_Mem_ColAd_Near_left
import Theorems.hex_d6.hex_3f.Thm_GlobalTheory_Mem_ColAd_eventually_congOne
import Theorems.hex_53.hex_10.Thm_GlobalTheory_Mem_ColAd_exists_cong
import Theorems.hex_14.hex_b1.Thm_GlobalTheory_Mem_ColAd_exists_rat
import Theorems.hex_64.hex_77.Thm_GlobalTheory_Mem_ColAd_finN_mem
import Theorems.hex_3b.hex_08.Thm_GlobalTheory_Mem_ColAd_finN_of_inf
import Theorems.hex_b4.hex_16.Thm_GlobalTheory_Mem_ColAd_isAutFunDef_of
import Theorems.hex_cd.hex_7d.Thm_GlobalTheory_Mem_ColAd_lT_apply
import Theorems.hex_bc.hex_1d.Thm_GlobalTheory_Mem_ColAd_lT_one
import Theorems.hex_2a.hex_50.Thm_GlobalTheory_Mem_ColAd_mem_cuspS
import Theorems.hex_34.hex_d3.Thm_GlobalTheory_Mem_ColAd_near_of_isPtOf
import Theorems.hex_54.hex_75.Thm_GlobalTheory_Mem_ColAd_near_one
import Theorems.hex_8f.hex_1d.Thm_GlobalTheory_Mem_ColAd_near_ptOf
import Theorems.hex_c8.hex_31.Thm_GlobalTheory_Mem_ColAd_prFi_of_mem
import Theorems.hex_db.hex_74.Thm_GlobalTheory_Mem_ColAd_valL_mem
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_Mem_ColAd_valL_smul
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_NormSum_RepAt_exists_rat
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_d4.hex_29.Thm_GlobalTheory_Proof_NarrowJetMoments_notMem_rowSG
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_ThetaMove_BadPrimes_bad_primes
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology
open scoped TensorProduct
namespace GlobalTheory.Mem.ColAd
structure PtLaw {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
    (S : GStep E K n) (b : S.β) (pt : DecoF E n ST SG Q → S.D b) (c : ℕ) : Prop where
  rat : ∀ γ : UF E n, ∃ g : S.G b, S.gam b g = ufGL E n γ ∧ S.chr b g = 1 ∧
    ∀ p, pt (((γ, 1, 1) : UF E n × GLG E n SG × GLQ E n Q) • p) = g • pt p
  lev : ∀ k : GLQ E n Q, (∀ P, k P ∈ prinCong n P.1 c) → ∃ g : S.G b, S.gam b g = 1 ∧ S.chr b g = 1 ∧
    ∀ p, pt (((1, 1, k) : UF E n × GLG E n SG × GLQ E n Q) • p) = g • pt p
theorem ptLaw_stepY {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} (y : Ys X n) (β : Type) [Fintype β]
    [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q) (pref : DecoF X.E n ST SG Q → Prop)
    (hy : ∀ N, ∅ ∈ y.ys N) (b : β) (c : ℕ)
    (hΘ : ∀ P : Q, ∀ k ∈ prinCong n P.1 c, ∃ h : k ∈ (Θ b P).H, (Θ b P).lam ⟨k, h⟩ = 1) :
    PtLaw (stepY ST y β Λ Θ pref) b (fun p : DecoF X.E n ST SG Q => ⟨(p, ∅), hy _⟩) c := by
  refine ⟨fun γ => ⟨(γ, 1, 1), rfl, ?_, fun p => Subtype.ext (Prod.ext rfl (Set.image_empty _).symm)⟩, fun k hk => ?_⟩
  · show (Λ b).chr 1 * (Θ b).chr 1 = 1
    rw [map_one, map_one, mul_one]
  · choose h1 h2 using fun P => hΘ P _ (hk P)
    refine ⟨(1, 1, ⟨k, fun P _ => h1 P⟩), map_one (ufGL X.E n), ?_, fun p => Subtype.ext (Prod.ext rfl (Set.image_empty _).symm)⟩
    show (Λ b).chr 1 * (Θ b).chr ⟨k, fun P _ => h1 P⟩ = 1
    rw [map_one, one_mul]
    exact (MonoidHom.finset_prod_apply _ _ _).trans (Finset.prod_eq_one fun P _ => h2 P)
theorem PtLaw.reRep {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}
    {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))} {S : GStep E K n} {b : S.β} {pt : DecoF E n ST SG Q → S.D b} {c : ℕ}
    (h : PtLaw S b pt c) (pref : ∀ b, S.D b → Prop) : PtLaw (S.reRep pref) b pt c := ⟨h.rat, h.lev⟩
section Form
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D) {n : ℕ} [NeZero n] (hn : V.rank = n) {ι : Type} [Fintype ι] (t : ι ≃ D.what₂.Tau)
  {K : Type} [Field K] [NumberField K] [StarRing K] (emb : ι → D.host.E →+* K) (σ : K →+* ℂ)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 D.host.E))} (S : GStep D.host.E K n) (b : S.β)
  (pt : DecoF D.host.E n ST SG Q → S.D b) (c : ℕ) (x₀ : GL (Fin n) (AfE D.host.F D.host.E)) (l : (Fr emb σ n → ℂ) →ₗ[ℂ] ℂ)
def adFun : (S.Cl → Fr emb σ n → ℂ) →ₗ[ℂ] (GA D V → ℂ) :=
  LinearMap.pi fun g => l ∘ₗ lT (Gr emb σ n) (infN θ V hn t g) ∘ₗ valL S emb σ b (pt (ptOf ST SG Q c (finN V hn g * x₀)))
variable {S b pt c emb σ} {lam : ι → DomWeight n} {φ : S.Cl → Fr emb σ n → ℂ}
theorem valL_near (hp : PtLaw S b pt c) (hφ : φ ∈ S.Fi emb σ lam) {x : GL (Fin n) (AfE D.host.F D.host.E)}
    {p p' : DecoF D.host.E n ST SG Q} (h : Near c x p) (h' : Near c x p') :
    valL S emb σ b (pt p') φ = valL S emb σ b (pt p) φ := by
  obtain ⟨k, hk, rfl⟩ := h.exists_smul h'
  obtain ⟨g, g1, g2, g3⟩ := hp.lev k hk
  rw [g3, valL_smul hφ]
  funext y
  simp [GStep.tr, trFr_apply, g1, g2, frMul_one]
variable {V x₀}
theorem adFun_eq (hG : V.gram = 1) (hx : x₀ ∈ UAd D.sp.cm n) (hp : PtLaw S b pt c) (hφ : φ ∈ S.Fi emb σ lam) {g : GA D V}
    {p : DecoF D.host.E n ST SG Q} (h : Near c (finN V hn g * x₀) p) :
    adFun θ V hn t emb σ S b pt c x₀ l φ g = l (lT (Gr emb σ n) (infN θ V hn t g) (valL S emb σ b (pt p) φ)) := by
  rw [← valL_near hp hφ h (near_ptOf D.sp.cm c (mul_mem (finN_mem hn hG g) hx))]
  rfl
theorem isAutFunDef_adFun (hθ : IsInfFam θ) (hG : V.gram = 1) (he : ∀ τ, embAt σ emb τ = tauE D (t τ)) (hx : x₀ ∈ UAd D.sp.cm n)
    (hp : PtLaw S b pt c) (hφ : φ ∈ S.Fi emb σ lam) : IsAutFunDef V (adFun θ V hn t emb σ S b pt c x₀ l φ) := by
  haveI := valC_finiteDimensional emb σ lam
  haveI : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  have hnr := fun g => near_ptOf (ST := ST) (SG := SG) (Q := Q) D.sp.cm c (mul_mem (finN_mem hn hG g) hx)
  refine isAutFunDef_of θ hn t hθ (Gr emb σ n) lam (fun g => valL S emb σ b (pt (ptOf ST SG Q c (finN V hn g * x₀))) φ)
    (fun g => valL_mem hφ _ _) (fun γ hγ g => ?_) ?_ (fun k hk g => by rw [map_mul, finN_of_inf hn hk, mul_one]) l
  · obtain ⟨δ, d1, d2⟩ := exists_rat θ hn t hθ hG hγ
    have h1 := (hnr g).left D.sp.cm δ
    rw [← d1, ← mul_assoc, ← map_mul] at h1
    obtain ⟨a, a1, a2, a3⟩ := hp.rat (ratHom D.sp.cm n δ)
    have e : ufGL D.host.E n (ratHom D.sp.cm n δ) = δ.1 := by
      obtain ⟨f, hf⟩ := (toGLm D.host.E n).surjective δ.1
      show toGLm D.host.E n (Formalism.UG.glEquiv δ.1) = δ.1
      rw [← hf, glEquiv_toGLm]
    rw [valL_near hp hφ h1 (hnr _), a3, valL_smul hφ]
    funext y
    rw [lT_apply, GStep.tr, trFr_apply, a1, a2, e, Units.val_one, map_one, one_mul]
    refine congrArg _ (Subtype.ext (funext fun τ => ?_))
    show ((δ.1⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map (embAt σ emb τ) *
      ((infN θ V hn t γ τ : Matrix (Fin n) (Fin n) ℂ) * y.1 τ) = y.1 τ
    rw [d2, he, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · obtain ⟨a, -, ha⟩ := exists_cong ST SG Q D.sp.cm (n := n) c
    have h1 := eventually_congOne hn x₀ a
    have ht : Tendsto (fun g : GA D V => g⁻¹) (𝓝 1) (𝓝 1) := by simpa using continuous_inv.tendsto (1 : GA D V)
    filter_upwards [h1, ht.eventually h1] with κ k1 k2 g
    have h2 := ha _ (mul_mem (mul_mem (inv_mem hx) (finN_mem hn hG κ)) hx) k1 (by
      rw [map_inv] at k2
      convert k2 using 1
      group) _ _ (hnr g)
    refine valL_near hp hφ ?_ (hnr _)
    convert h2 using 1
    rw [map_mul]
    group
variable (emb σ lam) in

def adForm (hθ : IsInfFam θ) (hG : V.gram = 1) (hs : V.SigOK) (hd : V.IsDefinite) (he : ∀ τ, embAt σ emb τ = tauE D (t τ))
    (hx : x₀ ∈ UAd D.sp.cm n) (hp : PtLaw S b pt c) : (S.Cl → Fr emb σ n → ℂ) →ₗ[ℂ] CuspS θ V :=
  LinearMap.codRestrict (CuspS θ V) (adFun θ V hn t emb σ S b pt c x₀ l ∘ₗ (S.Fi emb σ lam).subtype)
    (fun F => mem_cuspS θ hθ hG hs hd (isAutFunDef_adFun θ hn t l hθ hG he hx hp F.2)) ∘ₗ prFi S emb σ lam
theorem adForm_val (hθ : IsInfFam θ) (hG : V.gram = 1) (hs : V.SigOK) (hd : V.IsDefinite) (he : ∀ τ, embAt σ emb τ = tauE D (t τ))
    (hx : x₀ ∈ UAd D.sp.cm n) (hp : PtLaw S b pt c) (hφ : φ ∈ S.Fi emb σ lam) :
    (adForm θ hn t emb σ l lam hθ hG hs hd he hx hp φ).1 = adFun θ V hn t emb σ S b pt c x₀ l φ := by
  show adFun θ V hn t emb σ S b pt c x₀ l (prFi S emb σ lam φ).1 = _
  rw [prFi_of_mem hφ]
end Form
def colLin {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) :
    (C.cls 0 → C.Y 0 → ℂ) →ₗ[ℂ] (C.cls R.m → C.Y R.m → ℂ) where
  toFun := C.col
  map_add' φ ψ := by
    unfold ColumnChain.col
    generalize R.m = n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext j
      simp only [Formalism.ThetaLiftIndependence.chainOpM, Formalism.ThetaLiftIndependence.kerOpM, ih, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a φ := by
    unfold ColumnChain.col
    generalize R.m = n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext j
      simp only [Formalism.ThetaLiftIndependence.chainOpM, Formalism.ThetaLiftIndependence.kerOpM, ih, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
def topVec {ι : Type} [Fintype ι] {n : ℕ} (sg : ι → DomWeight n) : Pol ℂ ι n :=
  ((Real.sqrt (Module.finrank ℂ (VV ℂ sg)) : ℝ) : ℂ) • (extV ℂ sg).1
end GlobalTheory.Mem.ColAd
namespace GlobalTheory.Mem.Col2.ColIn
open GlobalTheory.Mem.ColAd GlobalTheory.Mem.Chr
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : ColIn B X)
instance neZeroN (R : Ranks) (j : ℕ) : NeZero (R.N j) := ⟨(R.N_pos j).ne'⟩
instance neZeroN' (R : Ranks) : NeZero (R.N R.m - 1) := ⟨by have := R.m_add_three_le_k; unfold Ranks.N; omega⟩
theorem zero_succ_ne (R : Ranks) : 0 + 1 ≠ R.m := by have := R.two_le_m; omega
def depTop (a : I.ι) : ℕ := topDep B.R (I.cst a).M + 1
def baseTop (u : B.Word) (a : I.ι) : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u B.R.m :=
  tilF (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u (DecoF.base _ _ _ _ _)
variable {I}
theorem Ok.gram_X (h : I.Ok) (j : ℕ) : (B.sp.X j).gram = 1 := by
  obtain ⟨hs, h1, -⟩ := h.spaces
  rw [h1 j]
  refine Matrix.ext fun i i' => (Formalism.BasicNotions.Examples₂.stdSpace_gram_apply hs _ _ _ _ i i').trans ?_
  simp [Matrix.one_apply, Formalism.BasicNotions.Examples₂.sgn]
theorem Ok.exists_isPtOf (h : I.Ok) (u : B.Word) (a : I.ι) {n : ℕ}
    (p : DecoF B.host.E n ((B.primes X).vT u) (B.primes X).vGs (I.Q a)) : ∃ x, IsPtOf B.sp.cm x p := by
  classical
  obtain ⟨hX, hPr, -⟩ := base_fields_primes_ok B X
  have hd : Disjoint ((B.primes X).vT u) (rowSG (B.primes X) I.sel (I.tup a)) := Finset.disjoint_left.2 fun P h1 h2 =>
    GlobalTheory.Proof.NarrowJetMoments.notMem_rowSG hPr h.sel_ok (hPr.T_prime u) (h.T_mem u) (hPr.T_ne_g u) h2 (T_mem_vT hPr u ⟨P, h1⟩)
  refine PtExist.exists_isPtOf_cm B.sp.cm n _ _ _ p (hd.mono_right Finset.subset_union_left) (hd.mono_right Finset.subset_union_right)
    ((LevTwist.levOk_twists B X I h).2.1.mono_right (I.Q_subset_SQ a)) fun P hP => ?_
  have h1 := GlobalTheory.ThetaMove.BadPrimes.bad_primes B.fields (B.primes X) I.sel I.S (I.tup a) u hX hPr h.sel_ok (h.T_mem u) h.g_mem P
  unfold Sall at h1
  simp only [Finset.mem_union] at h1 hP ⊢
  exact (h1 hP).1
def Ok.xTop (h : I.Ok) (u : B.Word) (a : I.ι) : GL (Fin (B.R.N B.R.m)) (AfE B.host.F B.host.E) :=
  (h.exists_isPtOf u a (I.baseTop u a)).choose
theorem Ok.xTop_spec (h : I.Ok) (u : B.Word) (a : I.ι) : IsPtOf B.sp.cm (h.xTop u a) (I.baseTop u a) :=
  (h.exists_isPtOf u a (I.baseTop u a)).choose_spec
end GlobalTheory.Mem.Col2.ColIn
namespace GlobalTheory.Mem.Col2.TC
open GlobalTheory.Mem.ColAd GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Col2.ColIn (zero_succ_ne)
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
def ptAt (u : B.Word) (a : I.ι) {j : ℕ} (hj : j + 1 ≠ B.R.m) (b : Idx I.sel (I.tup a) (I.idx a) j)
    (p : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u j) : (I.stp u a j).D b :=
  ⟨(p, ∅), by rw [ysAt_ys_of_ne I.sel (I.tup a) (I.cst a) hj]; rfl⟩
theorem ptLaw_zero (u : B.Word) (b : Idx I.sel (I.tup I.mu0) (I.idx I.mu0) 0) (c : ℕ) :
    PtLaw (I.stp u I.mu0 0) b (I.ptAt u I.mu0 (zero_succ_ne B.R) b) c :=
  PtLaw.reRep (S := I.stp0 u I.mu0 0) (ptLaw_stepY _ _ _ _ _
    (fun N => by rw [ysAt_ys_of_ne I.sel _ _ (zero_succ_ne B.R)]; rfl) b c fun P =>
      absurd (I.twistPrimes_reference_tuple_eq_empty ▸ P.2 : P.1 ∈ (∅ : Finset _)) (Finset.notMem_empty _)) _
theorem ptLaw_top (u : B.Word) (a : I.ι) : PtLaw (I.stp u a B.R.m) (idxTop I.sel (I.tup a) (I.idx a))
    (I.ptAt u a (Nat.succ_ne_self _) (idxTop I.sel (I.tup a) (I.idx a))) (I.depTop a) :=
  PtLaw.reRep (S := I.stp0 u a B.R.m) (ptLaw_stepY _ _ _ _ _
    (fun N => by rw [ysAt_ys_of_ne I.sel _ _ (Nat.succ_ne_self _)]; rfl) _ _ fun P k hk => by
      have e : levQAt I.sel (I.tup a) (I.idx a) (I.Tp a) B.R.m (idxTop I.sel (I.tup a) (I.idx a)) =
          levQTop B.R I.sel (I.tup a) (topDep B.R (I.cst a).M) := topLevAt_levQ_m I.Ch I.sel (I.tup a) I.Ps _
      rw [e]
      exact ⟨prinCong_le_levCong _ _ _ hk, levCong_lam_prinCong _ _ _ hk⟩) _
def funTop (u : B.Word) (a : I.ι) (w : Pol ℂ (Tau B.R) (B.R.N B.R.m - 1)) :
    (Fr B.fields.emb B.embLL (B.R.N B.R.m) → ℂ) →ₗ[ℂ] ℂ :=
  (pairB (K := ℂ) (I.perIn u a).sgT).flip w ∘ₗ (I.perIn u a).br B.fields.emb B.embLL (B.hcW u) ∘ₗ
    polOf (Gr B.fields.emb B.embLL (B.R.N B.R.m)) (shiftOf (lamT (B.hcW u) B.R.m)) (fr0 B.fields.emb B.embLL (B.R.N B.R.m))
variable {I}
variable (h : I.Ok) (l : I.Laws) (Z : Later B (I.cols l)) {θ : InfF (I.rec7 l Z)} (hθ : IsInfFam θ)
def eT : Tau B.R ≃ (I.rec7 l Z).what₂.Tau := Equiv.refl _
theorem embAt_eq (τ : Tau B.R) : embAt B.embLL B.fields.emb τ = tauE (I.rec7 l Z) (eT l Z τ) := B.fields_embC τ
def finX {j : ℕ} (hj : j ≤ B.R.m) : Formalism.L2.Theta.GA (I.rec7 l Z) ((I.rec7 l Z).sp.X j) →* GL (Fin (B.R.N j)) (AfE B.host.F B.host.E) :=
  finN (D := I.rec7 l Z) _ (B.sp.X_rank j hj)
variable (θ) in

def infX {j : ℕ} (hj : j ≤ B.R.m) : Formalism.L2.Theta.GA (I.rec7 l Z) ((I.rec7 l Z).sp.X j) →* (Tau B.R → GL (Fin (B.R.N j)) ℂ) :=
  infN θ _ (B.sp.X_rank j hj) (eT l Z)
def src (u : B.Word) : Z.W.Mu u →ₗ[ℂ] ((I.stp u I.mu0 0).Cl → Fr B.fields.emb B.embLL (B.R.N 0) → ℂ) :=
  ((I.cols l).mem u).A.Mram.subtype ∘ₗ (Z.W.eMu u).toLinearMap
theorem src_mem (u : B.Word) (φ : Z.W.Mu u) :
    src l Z u φ ∈ (I.stp u I.mu0 0).Fi B.fields.emb B.embLL (lamT (B.hcW u) 0) := (Z.W.eMu u φ).2.1
def topF (u : B.Word) (a : I.ι) : Z.W.Mu u →ₗ[ℂ] ((I.stp u a B.R.m).Cl → Fr B.fields.emb B.embLL (B.R.N B.R.m) → ℂ) :=
  colLin (I.chain l u a) ∘ₗ ((I.cols l).e0Tw u a).toLinearMap ∘ₗ src l Z u
def Carries (u : B.Word) (a : I.ι) : Prop :=
  ∀ i < B.R.m, ∀ φ ∈ (I.stp u a i).Fi B.fields.emb B.embLL (lamT (B.hcW u) i),
    (I.chain l u a).K i φ ∈ (I.stp u a (i + 1)).Fi B.fields.emb B.embLL (lamT (B.hcW u) (i + 1))
def colZero (u : B.Word) : Z.W.Mu u →ₗ[ℂ] CuspS θ ((I.rec7 l Z).sp.X 0) :=
  adForm (D := I.rec7 l Z) θ (B.sp.X_rank 0 (Nat.zero_le _)) (eT l Z) B.fields.emb B.embLL
    (LinearMap.proj (fr0 B.fields.emb B.embLL (B.R.N 0))) (lamT (B.hcW u) 0) hθ (h.gram_X 0) (B.sp.X_sig 0)
    (B.sp.X_def 0 (Nat.zero_le _)) (embAt_eq l Z) (one_mem _) (I.ptLaw_zero u (l.idx0 I.mu0).some 0) ∘ₗ src l Z u
def colTop (u : B.Word) (a : I.ι) (w : Pol ℂ (Tau B.R) (B.R.N B.R.m - 1)) :
    Z.W.Mu u →ₗ[ℂ] CuspS θ ((I.rec7 l Z).sp.X B.R.m) :=
  adForm (D := I.rec7 l Z) θ (B.sp.X_rank B.R.m le_rfl) (eT l Z) B.fields.emb B.embLL (I.funTop u a w) (lamT (B.hcW u) B.R.m) hθ
    (h.gram_X _) (B.sp.X_sig _) (B.sp.X_def _ le_rfl) (embAt_eq l Z) (h.xTop_spec u a).uni (I.ptLaw_top u a) ∘ₗ topF l Z u a
def colAFw (w : Pol ℂ (Tau B.R) (B.R.N B.R.m - 1)) (u : (I.rec7 l Z).what₂.Word) (μ : (I.rec7 l Z).what₂.Tup) (j : ℕ) :
    (I.rec7 l Z).what₂.Mu u →ₗ[ℂ] CuspS θ ((I.rec7 l Z).sp.X j) :=
  if h0 : j = 0 then h0 ▸ colZero h l Z hθ u else if hm : j = B.R.m then hm ▸ colTop h l Z hθ u μ w else 0
def colAF (u : (I.rec7 l Z).what₂.Word) (μ : (I.rec7 l Z).what₂.Tup) (j : ℕ) :
    (I.rec7 l Z).what₂.Mu u →ₗ[ℂ] CuspS θ ((I.rec7 l Z).sp.X j) :=
  colAFw h l Z hθ (topVec B.wts.sgTrue) u μ j
theorem colZero_apply (u : B.Word) (φ : Z.W.Mu u) (g : Formalism.L2.Theta.GA (I.rec7 l Z) ((I.rec7 l Z).sp.X 0))
    (p : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup I.mu0) u 0)
    (hp : Near 0 (finX l Z (Nat.zero_le _) g) p) :
    (colZero h l Z hθ u φ).1 g =
      valL (I.stp u I.mu0 0) B.fields.emb B.embLL _ (I.ptAt u I.mu0 (zero_succ_ne B.R) (l.idx0 I.mu0).some p) (src l Z u φ)
        (frL _ (infX l Z θ (Nat.zero_le _) g) (fr0 B.fields.emb B.embLL (B.R.N 0))) :=
  (congrFun (adForm_val (D := I.rec7 l Z) θ _ _ _ hθ (h.gram_X 0) (B.sp.X_sig 0) (B.sp.X_def 0 (Nat.zero_le _)) (embAt_eq l Z) (one_mem _) (I.ptLaw_zero u _ 0)
    (src_mem l Z u φ)) g).trans
    (adFun_eq (D := I.rec7 l Z) θ _ _ _ (h.gram_X 0) (one_mem _) (I.ptLaw_zero u _ 0) (src_mem l Z u φ) ((mul_one (finX l Z (Nat.zero_le _) g)).symm ▸ hp :
      Near 0 (finX l Z (Nat.zero_le _) g * 1) p))
theorem colTop_apply (u : B.Word) (a : I.ι) (w) (φ : Z.W.Mu u)
    (hφ : topF l Z u a φ ∈ (I.stp u a B.R.m).Fi B.fields.emb B.embLL (lamT (B.hcW u) B.R.m))
    (g : Formalism.L2.Theta.GA (I.rec7 l Z) ((I.rec7 l Z).sp.X B.R.m))
    {x₀ : GL (Fin (B.R.N B.R.m)) (AfE B.host.F B.host.E)} (hx : x₀ ∈ UAd B.sp.cm _)
    (h₀ : Near (I.depTop a) x₀ (I.baseTop u a)) (p : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u B.R.m)
    (hp : Near (I.depTop a) (finX l Z le_rfl g * x₀) p) :
    (colTop h l Z hθ u a w φ).1 g = I.funTop u a w (lT _ (infX l Z θ le_rfl g)
      (valL (I.stp u a B.R.m) B.fields.emb B.embLL (idxTop I.sel (I.tup a) (I.idx a)) (topPt I.sel (I.tup a) (I.cst a) u p) (topF l Z u a φ))) :=
  (congrFun (adForm_val (D := I.rec7 l Z) θ _ _ _ hθ (h.gram_X _) (B.sp.X_sig _) (B.sp.X_def _ le_rfl) (embAt_eq l Z) (h.xTop_spec u a).uni (I.ptLaw_top u a)
    hφ) g).trans
    (adFun_eq (D := I.rec7 l Z) θ _ _ _ (h.gram_X _) (h.xTop_spec u a).uni (I.ptLaw_top u a) hφ
      (Near.change B.sp.cm hx (h.xTop_spec u a).uni h₀ (near_of_isPtOf (h.xTop_spec u a) _) hp))
example (u : B.Word) (φ : Z.W.Mu u) : (colZero h l Z hθ u φ).1 1 =
    valL (I.stp u I.mu0 0) B.fields.emb B.embLL _ (I.ptAt u I.mu0 (zero_succ_ne B.R) (l.idx0 I.mu0).some (DecoF.base _ _ _ _ _))
      (src l Z u φ) (fr0 B.fields.emb B.embLL (B.R.N 0)) := by
  rw [colZero_apply h l Z hθ u φ 1 (DecoF.base _ _ _ _ _) (by rw [map_one]; exact near_one 0), map_one]
  exact congrFun (lT_one _ _) _
example (u : B.Word) (a : I.ι) (w) (φ : Z.W.Mu u)
    (hφ : topF l Z u a φ ∈ (I.stp u a B.R.m).Fi B.fields.emb B.embLL (lamT (B.hcW u) B.R.m)) :
    (colTop h l Z hθ u a w φ).1 1 = I.funTop u a w
      (valL (I.stp u a B.R.m) B.fields.emb B.embLL (idxTop I.sel (I.tup a) (I.idx a)) (topPt I.sel (I.tup a) (I.cst a) u (I.baseTop u a)) (topF l Z u a φ)) := by
  rw [colTop_apply h l Z hθ u a w φ hφ 1 (h.xTop_spec u a).uni (near_of_isPtOf (h.xTop_spec u a) _) (I.baseTop u a)
    (by rw [map_one, one_mul]; exact near_of_isPtOf (h.xTop_spec u a) _), map_one, lT_one]
example {ψ} (Rc : RecFun (I.rec7 l Z) θ ψ) : RecFun (I.rec7 l Z) θ ψ := { Rc with col := colAF h l Z hθ }
end GlobalTheory.Mem.Col2.TC
end


