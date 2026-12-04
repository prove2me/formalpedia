-- Prove2me | Definitions.hex_7c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRootNeg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRootNeg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:14:41.946709+00:00
-- url     : https://prove2.me/theorems/7cd29687-447d-5b63-afe2-e461c3fc1b83
-- title:
--   Casimir Lt Add Root Neg
-- statement:
--   Definitions and structural lemmas for Casimir Lt Add Root Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRootNeg.lean

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_ff.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinimalKTypeSecondMember
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetryStatement
import Theorems.hex_83.hex_9a.Thm_Formalism_BasicNotions_TH_X_mul_pderiv_monomial
import Theorems.hex_99.hex_6c.Thm_Formalism_BasicNotions_TH_cartan1
import Theorems.hex_7c.hex_c4.Thm_Formalism_BasicNotions_TH_cartan2
import Theorems.hex_b9.hex_77.Thm_Formalism_BasicNotions_TH_fockAct2_Eab
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_FockAlg_MinFirst_hw_map
import Theorems.hex_31.hex_45.Thm_GlobalTheory_FockAlg_MinFirst_isKC_diag
import Theorems.hex_52.hex_42.Thm_GlobalTheory_FockAlg_MinFirst_mem_hwSub
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_FockAlg_MinFirst_ofType_of_hw
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_FockAlg_MinSecond_ofType_equiv
import Theorems.hex_ad.hex_3f.Thm_GlobalTheory_FockAlg_MinSecond_symm_equivariant
import Theorems.hex_7d.hex_b0.Thm_GlobalTheory_FockAlg_harmonic_homog_of_type
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_f4.hex_5f.Thm_GlobalTheory_JointHarm_IsSide_mem_hwSub
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_13.hex_f0.Thm_GlobalTheory_T_fock_dualPair_swap_symmetry
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_TensorHW_isKC_diag
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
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
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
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
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH MvPolynomial
namespace GlobalTheory.SteepSmall
theorem coeff_diag {σ : Type*} (A : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) (w : (σ →₀ ℕ) → ℂ)
    (hA : ∀ α, A (monomial α 1) = w α • monomial α 1) (g : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    coeff α (A g) = w α * coeff α g := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial u a =>
    have h : monomial u a = a • monomial u (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, hA, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, coeff_smul, smul_eq_mul,
      coeff_monomial]
    by_cases h' : u = α
    · subst h'; simp; ring
    · simp [h']
  | add p q hp hq => simp [map_add, coeff_add, hp, hq, mul_add]
theorem eig_supp {σ : Type*} (A : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) (w : (σ →₀ ℕ) → ℂ)
    (hA : ∀ α, A (monomial α 1) = w α • monomial α 1) (g : MvPolynomial σ ℂ) (c : ℂ)
    (hg : A g = c • g) {α : σ →₀ ℕ} (hα : α ∈ g.support) : w α = c := by
  have h1 := coeff_diag A w hA g α
  rw [hg, coeff_smul, smul_eq_mul] at h1
  have h2 : coeff α g ≠ 0 := mem_support_iff.1 hα
  exact (mul_right_cancel₀ h2 h1).symm
theorem homog_of_harmVec {P' Q' R S : ℕ} {x : ℚ} {μ : Ix R S → ℚ} {f : Pol P' Q' R S}
    (hf : GlobalTheory.RealLift.IsHarmVec x μ f) :
    ∃ d : ℕ, (d : ℚ) = degW (cPair P' Q') μ ∧ f ∈ homog (Ix P' Q' × Ix R S) d := by
  obtain ⟨hh, -, hw0, hw⟩ := hf
  obtain ⟨s1, -, -⟩ := GlobalTheory.T.fock_dualPair_swap_symmetry R S P' Q'
  set e := GlobalTheory.FockAlg.MinSecond.swapPol R S P' Q'
  have h1 : ∀ Z v, e (fockAct1 R S P' Q' Z v) = fockAct2 P' Q' R S Z (e v) := s1
  have hsymm := GlobalTheory.FockAlg.MinSecond.symm_equivariant e _ _ h1
  have hhw : e.symm f ∈ hwSub (fockAct1 R S P' Q') μ :=
    GlobalTheory.FockAlg.MinFirst.hw_map e.symm.toLinearMap (fun Z _ v => hsymm Z v) hw
  have hot := GlobalTheory.FockAlg.MinFirst.ofType_of_hw hhw
  have h2 := GlobalTheory.FockAlg.MinSecond.ofType_equiv e _ _ h1 μ _ hot
  rw [e.apply_symm_apply] at h2
  exact (GlobalTheory.FockAlg.harmonic_homog_of_type P' Q' R S).2 μ f hw0 h2 hh
end GlobalTheory.SteepSmall
namespace GlobalTheory.SteepSmall
open Formalism.BasicNotions.TH MvPolynomial
theorem mono_eqs {P' Q' R S : ℕ} {x : ℚ} {μ : Ix R S → ℚ} {f : Pol P' Q' R S}
    (hf : GlobalTheory.RealLift.IsHarmVec x μ f) {α : Ix P' Q' × Ix R S →₀ ℕ} (hα : α ∈ f.support) :
    (∀ i : Fin P', (∑ k : Fin R, (α (.inl i, .inl k) : ℚ)) - (∑ l : Fin S, (α (.inl i, .inr l) : ℚ)) +
      cPair R S = x) ∧
    (∀ j : Fin Q', (∑ l : Fin S, (α (.inr j, .inr l) : ℚ)) - (∑ k : Fin R, (α (.inr j, .inl k) : ℚ)) -
      cPair R S = x) ∧
    (∀ k : Fin R, (∑ i : Fin P', (α (.inl i, .inl k) : ℚ)) - (∑ j : Fin Q', (α (.inr j, .inl k) : ℚ)) =
      shiftNu (cPair P' Q') μ (.inl k)) ∧
    (∀ l : Fin S, (∑ j : Fin Q', (α (.inr j, .inr l) : ℚ)) - (∑ i : Fin P', (α (.inl i, .inr l) : ℚ)) =
      shiftNu (cPair P' Q') μ (.inr l)) := by
  have hrow : ∀ a : Ix P' Q', (∑ c, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) = (x : ℂ) := by
    intro a
    have hK := hf.2.1 (Eab a a) (GlobalTheory.FockAlg.MinFirst.isKC_diag _)
    have h := eig_supp _ _ (fun β => cartan1 (r := R) (s := S) a β) f _ hK hα
    rw [h, Eab, Matrix.trace_single_eq_same, mul_one]
  have hcol : ∀ c : Ix R S, (∑ a, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) = ((μ c : ℚ) : ℂ) := by
    intro c
    have hw := ((GlobalTheory.FockAlg.MinFirst.mem_hwSub _ _ _).1 hf.2.2.2).1 c
    exact eig_supp _ _ (fun β => cartan2 (p := P') (q := Q') c β) f _ (sub_eq_zero.1 hw) hα
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_, fun l => ?_⟩
  · have h := hrow (.inl i)
    simp only [Fintype.sum_sum_type, lineSign, one_mul, neg_one_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    apply Rat.cast_injective (α := ℂ)
    push_cast [cPair]
    linear_combination h
  · have h := hrow (.inr j)
    simp only [Fintype.sum_sum_type, lineSign, one_mul, neg_one_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    apply Rat.cast_injective (α := ℂ)
    push_cast [cPair]
    linear_combination h
  · have h := hcol (.inl k)
    simp only [Fintype.sum_sum_type, lineSign, one_mul, neg_one_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    apply Rat.cast_injective (α := ℂ)
    push_cast [cPair, shiftNu]
    linear_combination h
  · have h := hcol (.inr l)
    simp only [Fintype.sum_sum_type, lineSign, one_mul, neg_one_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    apply Rat.cast_injective (α := ℂ)
    push_cast [cPair, shiftNu]
    linear_combination h
end GlobalTheory.SteepSmall
namespace GlobalTheory.SteepSmall
open Formalism.BasicNotions.TH MvPolynomial
theorem det_kill {σ : Type*} {n : ℕ} (φ : Fin n × Fin n → σ) (hφ : Function.Injective φ)
    (g : Fin n → MvPolynomial σ ℂ) (h : ∀ m, ∑ i, X (φ (m, i)) * g i = 0) : ∀ i, g i = 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ) :=
    (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).map (rename φ)
  have hdet : M.det ≠ 0 := by
    have h1 : M.det = rename φ (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det := by
      rw [AlgHom.map_det]; rfl
    rw [h1]
    intro h0
    apply Matrix.det_mvPolynomialX_ne_zero (Fin n) ℂ
    exact rename_injective φ hφ (by rw [h0, map_zero])
  have hM : M.mulVec g = 0 := by
    funext m
    simpa [M, Matrix.mulVec, dotProduct, Matrix.mvPolynomialX] using h m
  have h2 : (M.adjugate * M).mulVec g = 0 := by
    rw [← Matrix.mulVec_mulVec, hM, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at h2
  intro i
  have h3 := congrFun h2 i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply] at h3
  exact h3.resolve_left hdet
theorem pderiv_eq_zero_of {σ : Type*} (f : MvPolynomial σ ℂ) (v : σ)
    (h : ∀ α ∈ f.support, α v = 0) : pderiv v f = 0 := by
  classical
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [pderiv_monomial, h α hα]
  simp
theorem support_zero_of_pderiv {σ : Type*} (f : MvPolynomial σ ℂ) (v : σ)
    (h : pderiv v f = 0) : ∀ α ∈ f.support, α v = 0 := by
  classical
  intro α hα
  have hd := coeff_diag (LinearMap.mulLeft ℂ (X v) ∘ₗ (pderiv v).toLinearMap) (fun β => ((β v : ℕ) : ℂ))
    (fun β => by simpa using Formalism.BasicNotions.TH.X_mul_pderiv_monomial v β) f α
  have h0 : (LinearMap.mulLeft ℂ (X v) ∘ₗ (pderiv v).toLinearMap) f = 0 := by simp [h]
  rw [h0, coeff_zero] at hd
  have hc : coeff α f ≠ 0 := mem_support_iff.1 hα
  have := (mul_eq_zero.1 hd.symm).resolve_right hc
  exact_mod_cast this
end GlobalTheory.SteepSmall
namespace GlobalTheory.SteepSmall
open Formalism.BasicNotions.TH MvPolynomial
theorem cauchy_u {P' Q' R S : ℕ} (Q : ℕ) (hS : Q + P' ≤ S) (f : Pol P' Q' R S) (l₀ : Fin S)
    (hl₀ : (l₀ : ℕ) < Q) (ht : ∀ α ∈ f.support, ∀ j l, α (.inr j, .inr l) = 0)
    (hE : ∀ l' : Fin S, Q ≤ (l' : ℕ) → fockAct2 P' Q' R S (Eab (.inr l₀) (.inr l')) f = 0) :
    ∀ α ∈ f.support, ∀ i, α (.inl i, .inr l₀) = 0 := by
  classical
  have hpt : ∀ j l, pderiv ((.inr j, .inr l) : Ix P' Q' × Ix R S) f = 0 :=
    fun j l => pderiv_eq_zero_of f _ (fun α hα => ht α hα j l)
  have key : ∀ l' : Fin S, l₀ ≠ l' → fockAct2 P' Q' R S (Eab (.inr l₀) (.inr l')) f =
      -∑ i : Fin P', X ((.inl i, .inr l') : Ix P' Q' × Ix R S) * pderiv (.inl i, .inr l₀) f := by
    intro l' hne
    rw [fockAct2_Eab, LinearMap.sum_apply, Fintype.sum_sum_type]
    simp [omE, raiB, lowB, linePos, hne, Derivation.leibniz, pderiv_X_of_ne, hpt, Finset.sum_neg_distrib]
  have hg := det_kill (n := P')
    (fun mi => ((.inl mi.2, .inr ⟨Q + mi.1, by omega⟩) : Ix P' Q' × Ix R S))
    (by
      intro x y hxy
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at hxy
      exact Prod.ext (Fin.ext (by omega)) hxy.1)
    (fun i => pderiv (.inl i, .inr l₀) f)
    (fun m => by
      have h1 := hE ⟨Q + m, by omega⟩ (by simp)
      rw [key _ (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)] at h1
      simpa using h1)
  intro α hα i
  exact support_zero_of_pderiv f _ (hg i) α hα
theorem cauchy_w {P' Q' R S : ℕ} (P : ℕ) (hR : P + Q' ≤ R) (f : Pol P' Q' R S) (k₀ : Fin R)
    (hk₀ : (k₀ : ℕ) < P) (hs : ∀ α ∈ f.support, ∀ i k, α (.inl i, .inl k) = 0)
    (hE : ∀ k' : Fin R, P ≤ (k' : ℕ) → fockAct2 P' Q' R S (Eab (.inl k₀) (.inl k')) f = 0) :
    ∀ α ∈ f.support, ∀ j, α (.inr j, .inl k₀) = 0 := by
  classical
  have hps : ∀ i k, pderiv ((.inl i, .inl k) : Ix P' Q' × Ix R S) f = 0 :=
    fun i k => pderiv_eq_zero_of f _ (fun α hα => hs α hα i k)
  have key : ∀ k' : Fin R, k₀ ≠ k' → fockAct2 P' Q' R S (Eab (.inl k₀) (.inl k')) f =
      -∑ j : Fin Q', X ((.inr j, .inl k') : Ix P' Q' × Ix R S) * pderiv (.inr j, .inl k₀) f := by
    intro k' hne
    rw [fockAct2_Eab, LinearMap.sum_apply, Fintype.sum_sum_type]
    simp [omE, raiB, lowB, linePos, hne, Derivation.leibniz, pderiv_X_of_ne, hps, Finset.sum_neg_distrib]
  have hg := det_kill (n := Q')
    (fun mj => ((.inr mj.2, .inl ⟨P + mj.1, by omega⟩) : Ix P' Q' × Ix R S))
    (by
      intro x y hxy
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at hxy
      exact Prod.ext (Fin.ext (by omega)) hxy.1)
    (fun j => pderiv (.inr j, .inl k₀) f)
    (fun m => by
      have h1 := hE ⟨P + m, by omega⟩ (by simp)
      rw [key _ (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)] at h1
      simpa using h1)
  intro α hα j
  exact support_zero_of_pderiv f _ (hg j) α hα
end GlobalTheory.SteepSmall
namespace GlobalTheory.SteepSmall
open Formalism.BasicNotions.TH MvPolynomial
theorem abs_le_add_of_sub {s w ν : ℚ} (hs : 0 ≤ s) (hw : 0 ≤ w) (h : s - w = ν) : |ν| ≤ s + w := by
  rw [← h]; exact abs_le.2 ⟨by linarith, by linarith⟩
theorem col_min {P' Q' R S : ℕ} {x : ℚ} {μ : Ix R S → ℚ} {f : Pol P' Q' R S}
    (hf : GlobalTheory.RealLift.IsHarmVec x μ f) {α : Ix P' Q' × Ix R S →₀ ℕ} (hα : α ∈ f.support) :
    (∀ k : Fin R, (∑ i : Fin P', (α (.inl i, .inl k) : ℚ)) =
        (|shiftNu (cPair P' Q') μ (.inl k)| + shiftNu (cPair P' Q') μ (.inl k)) / 2 ∧
      (∑ j : Fin Q', (α (.inr j, .inl k) : ℚ)) =
        (|shiftNu (cPair P' Q') μ (.inl k)| - shiftNu (cPair P' Q') μ (.inl k)) / 2) ∧
    (∀ l : Fin S, (∑ j : Fin Q', (α (.inr j, .inr l) : ℚ)) =
        (|shiftNu (cPair P' Q') μ (.inr l)| + shiftNu (cPair P' Q') μ (.inr l)) / 2 ∧
      (∑ i : Fin P', (α (.inl i, .inr l) : ℚ)) =
        (|shiftNu (cPair P' Q') μ (.inr l)| - shiftNu (cPair P' Q') μ (.inr l)) / 2) := by
  set ν := shiftNu (cPair P' Q') μ with hν
  obtain ⟨-, -, hK, hL⟩ := mono_eqs hf hα
  obtain ⟨d, hd, hmem⟩ := homog_of_harmVec hf
  have hhom : IsHomogeneous f d := (mem_homogeneousSubmodule d f).1 hmem
  have hdeg := hhom (mem_support_iff.1 hα)
  have hw1 : (Finsupp.weight 1) α = ∑ c, α c := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [hw1] at hdeg
  have hsum : (∑ c : Ix P' Q' × Ix R S, (α c : ℚ)) = ∑ c : Ix R S, |ν c| := by
    rw [hν, ← degW, ← hd, ← hdeg]; push_cast; rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sum_type] at hsum
  simp only [Fintype.sum_sum_type] at hsum
  have hk : ∀ k : Fin R, |ν (.inl k)| ≤ (∑ i : Fin P', (α (.inl i, .inl k) : ℚ)) +
      ∑ j : Fin Q', (α (.inr j, .inl k) : ℚ) := fun k =>
    abs_le_add_of_sub (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity) (hK k)
  have hl : ∀ l : Fin S, |ν (.inr l)| ≤ (∑ j : Fin Q', (α (.inr j, .inr l) : ℚ)) +
      ∑ i : Fin P', (α (.inl i, .inr l) : ℚ) := fun l =>
    abs_le_add_of_sub (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity) (hL l)
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  have s2 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hl l
  have hl' : ∀ l : Fin S, (∑ i : Fin P', (α (.inl i, .inr l) : ℚ)) + ∑ j : Fin Q', (α (.inr j, .inr l) : ℚ) =
      (∑ j : Fin Q', (α (.inr j, .inr l) : ℚ)) + ∑ i : Fin P', (α (.inl i, .inr l) : ℚ) := fun l => add_comm _ _
  simp only [hl'] at hsum
  have e1 := (Finset.sum_eq_sum_iff_of_le fun k (_ : k ∈ Finset.univ) => hk k).1 (by linarith)
  have e2 := (Finset.sum_eq_sum_iff_of_le fun l (_ : l ∈ Finset.univ) => hl l).1 (by linarith)
  refine ⟨fun k => ?_, fun l => ?_⟩
  · have h1 := e1 k (Finset.mem_univ _); have h2 := hK k
    constructor <;> linarith
  · have h1 := e2 l (Finset.mem_univ _); have h2 := hL l
    constructor <;> linarith
end GlobalTheory.SteepSmall
namespace GlobalTheory.SteepSmall
open Formalism.BasicNotions.TH MvPolynomial
theorem row_sums {P' Q' R S : ℕ} {x : ℚ} {μ : Ix R S → ℚ} {f : Pol P' Q' R S}
    (hf : GlobalTheory.RealLift.IsHarmVec x μ f) {α : Ix P' Q' × Ix R S →₀ ℕ} (hα : α ∈ f.support) :
    (∑ k : Fin R, (|shiftNu (cPair P' Q') μ (.inl k)| + shiftNu (cPair P' Q') μ (.inl k)) / 2) -
      (∑ l : Fin S, (|shiftNu (cPair P' Q') μ (.inr l)| - shiftNu (cPair P' Q') μ (.inr l)) / 2) +
      P' * cPair R S = P' * x ∧
    (∑ l : Fin S, (|shiftNu (cPair P' Q') μ (.inr l)| + shiftNu (cPair P' Q') μ (.inr l)) / 2) -
      (∑ k : Fin R, (|shiftNu (cPair P' Q') μ (.inl k)| - shiftNu (cPair P' Q') μ (.inl k)) / 2) -
      Q' * cPair R S = Q' * x := by
  obtain ⟨hI, hJ, -, -⟩ := mono_eqs hf hα
  obtain ⟨hK, hL⟩ := col_min hf hα
  constructor
  · have h := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin P'))) => hI i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (f := fun i l => (α (.inl i, .inr l) : ℚ))] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [← Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => (hK k).1,
      ← Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => (hL l).2]
    linarith
  · have h := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin Q'))) => hJ j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (f := fun j k => (α (.inr j, .inl k) : ℚ))] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [← Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => (hL l).1,
      ← Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => (hK k).2]
    linarith
theorem sum_ite_lt (n m : ℕ) (h : m ≤ n) (c : ℚ) :
    ∑ l : Fin n, (if (l : ℕ) < m then (0 : ℚ) else c) = ((n - m : ℕ) : ℚ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < m then (0 : ℚ) else c) n, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) h,
    Finset.sum_congr rfl (fun l hl => if_pos (Finset.mem_Ico.1 hl).2),
    Finset.sum_congr rfl (fun l hl => if_neg (by have := (Finset.mem_Ico.1 hl).1; omega))]
  simp
theorem casK_lr {R S : ℕ} (μ : Ix R S → ℚ) (k : Fin R) (l : Fin S) :
    GlobalTheory.RealLift.casK (GlobalTheory.RealLift.addRoot μ (.inl k) (.inr l)) = GlobalTheory.RealLift.casK μ + 2 * μ (.inl k) + 1 -
      2 * μ (.inr l) + 1 + ((R : ℚ) - 1 - 2 * (k : ℕ)) - ((S : ℚ) - 1 - 2 * (l : ℕ)) := by
  simp only [GlobalTheory.RealLift.casK, GlobalTheory.RealLift.addRoot, Fintype.sum_sum_type, Sum.inl.injEq,
    reduceCtorEq, if_false, Sum.inr.injEq]
  have e1 : ∀ i : Fin R, (μ (.inl i) + (if i = k then 1 else 0) - 0) ^ 2 =
      μ (.inl i) ^ 2 + (if i = k then 2 * μ (.inl i) + 1 else 0) := by intro i; split_ifs <;> ring
  have e2 : ∀ j : Fin S, (μ (.inr j) + 0 - (if j = l then 1 else 0)) ^ 2 =
      μ (.inr j) ^ 2 + (if j = l then -2 * μ (.inr j) + 1 else 0) := by intro j; split_ifs <;> ring
  have e3 : ∀ i : Fin R, (μ (.inl i) + (if i = k then 1 else 0) - 0) * ((R : ℚ) - 1 - 2 * (i : ℕ)) =
      μ (.inl i) * ((R : ℚ) - 1 - 2 * (i : ℕ)) + (if i = k then (R : ℚ) - 1 - 2 * (i : ℕ) else 0) := by
    intro i; split_ifs <;> ring
  have e4 : ∀ j : Fin S, (μ (.inr j) + 0 - (if j = l then 1 else 0)) * ((S : ℚ) - 1 - 2 * (j : ℕ)) =
      μ (.inr j) * ((S : ℚ) - 1 - 2 * (j : ℕ)) - (if j = l then (S : ℚ) - 1 - 2 * (j : ℕ) else 0) := by
    intro j; split_ifs <;> ring
  simp only [e1, e2, e3, e4, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring
theorem casK_rl {R S : ℕ} (μ : Ix R S → ℚ) (l : Fin S) (k : Fin R) :
    GlobalTheory.RealLift.casK (GlobalTheory.RealLift.addRoot μ (.inr l) (.inl k)) = GlobalTheory.RealLift.casK μ + 2 * μ (.inr l) + 1 -
      2 * μ (.inl k) + 1 + ((S : ℚ) - 1 - 2 * (l : ℕ)) - ((R : ℚ) - 1 - 2 * (k : ℕ)) := by
  simp only [GlobalTheory.RealLift.casK, GlobalTheory.RealLift.addRoot, Fintype.sum_sum_type, Sum.inl.injEq,
    reduceCtorEq, if_false, Sum.inr.injEq]
  have e1 : ∀ i : Fin R, (μ (.inl i) + 0 - (if i = k then 1 else 0)) ^ 2 =
      μ (.inl i) ^ 2 + (if i = k then -2 * μ (.inl i) + 1 else 0) := by intro i; split_ifs <;> ring
  have e2 : ∀ j : Fin S, (μ (.inr j) + (if j = l then 1 else 0) - 0) ^ 2 =
      μ (.inr j) ^ 2 + (if j = l then 2 * μ (.inr j) + 1 else 0) := by intro j; split_ifs <;> ring
  have e3 : ∀ i : Fin R, (μ (.inl i) + 0 - (if i = k then 1 else 0)) * ((R : ℚ) - 1 - 2 * (i : ℕ)) =
      μ (.inl i) * ((R : ℚ) - 1 - 2 * (i : ℕ)) - (if i = k then (R : ℚ) - 1 - 2 * (i : ℕ) else 0) := by
    intro i; split_ifs <;> ring
  have e4 : ∀ j : Fin S, (μ (.inr j) + (if j = l then 1 else 0) - 0) * ((S : ℚ) - 1 - 2 * (j : ℕ)) =
      μ (.inr j) * ((S : ℚ) - 1 - 2 * (j : ℕ)) + (if j = l then (S : ℚ) - 1 - 2 * (j : ℕ) else 0) := by
    intro j; split_ifs <;> ring
  simp only [e1, e2, e3, e4, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring
end GlobalTheory.SteepSmall
namespace GlobalTheory.SteepSmall
open Formalism.BasicNotions.TH MvPolynomial
theorem steep_small : ∀ (P Q P' Q' R S : ℕ) (κ : ℤ), GlobalTheory.RealLift.Num P Q P' Q' R S κ →
    ∀ a b : Formalism.BasicNotions.TH.Ix R S, ¬ Formalism.BasicNotions.TH.sameBlock a b → ∀ f : Formalism.BasicNotions.TH.Pol P' Q' R S,
    GlobalTheory.RealLift.IsHarmVec (-((κ : ℚ) / 2))
      (fun c => GlobalTheory.RealLift.addRoot (GlobalTheory.RealLift.lam P Q R S κ) a b c - (κ : ℚ) / 2) f →
    GlobalTheory.RealLift.casK (GlobalTheory.RealLift.lam P Q R S κ) + ((R + S : ℕ) : ℚ) <
      GlobalTheory.RealLift.casK (GlobalTheory.RealLift.addRoot (GlobalTheory.RealLift.lam P Q R S κ) a b) := by
  intro P Q P' Q' R S κ hN a b hab f hf
  obtain ⟨hR, hS, hSP, hSQ, hev, hκe, hlt⟩ := hN
  subst hR hS
  have hκ2 : ((P + Q' + (Q + P') : ℕ) : ℤ) + 2 ≤ κ := by
    obtain ⟨n, hn⟩ := hev
    obtain ⟨m, hm⟩ := hκe
    have hn' : ((P + Q' + (Q + P') : ℕ) : ℤ) = (n : ℤ) + n := by exact_mod_cast hn
    omega
  have hκq : ((P : ℚ) + Q' + (Q + P')) + 2 ≤ (κ : ℚ) := by
    have := (Int.cast_le (R := ℚ)).2 hκ2
    push_cast at this
    linarith
  set Λ := GlobalTheory.RealLift.lam P Q (P + Q') (Q + P') κ with hΛ
  set μ := fun c => GlobalTheory.RealLift.addRoot Λ a b c - (κ : ℚ) / 2 with hμ
  obtain ⟨α, hα⟩ : ∃ α, α ∈ f.support := by
    obtain ⟨d, hd⟩ := ne_zero_iff.1 hf.2.2.1
    exact ⟨d, mem_support_iff.2 hd⟩
  have hnu_l : ∀ k : Fin (P + Q'), shiftNu (cPair P' Q') μ (.inl k) =
      (if (k : ℕ) < P then 0 else -((κ : ℚ) / 2 - cPair (P + Q') (Q + P'))) +
        ((if (Sum.inl k : Ix (P + Q') (Q + P')) = a then 1 else 0) -
          (if (Sum.inl k : Ix (P + Q') (Q + P')) = b then 1 else 0)) := by
    intro k
    simp only [shiftNu, hμ, GlobalTheory.RealLift.addRoot, hΛ, GlobalTheory.RealLift.lam, cPair]
    split_ifs <;> push_cast <;> ring
  have hnu_r : ∀ l : Fin (Q + P'), shiftNu (cPair P' Q') μ (.inr l) =
      (if (l : ℕ) < Q then 0 else -((κ : ℚ) / 2 + cPair (P + Q') (Q + P'))) +
        ((if (Sum.inr l : Ix (P + Q') (Q + P')) = a then 1 else 0) -
          (if (Sum.inr l : Ix (P + Q') (Q + P')) = b then 1 else 0)) := by
    intro l
    simp only [shiftNu, hμ, GlobalTheory.RealLift.addRoot, hΛ, GlobalTheory.RealLift.lam, cPair]
    split_ifs <;> push_cast <;> ring
  have hA : 1 ≤ (κ : ℚ) / 2 + cPair (P + Q') (Q + P') := by
    simp only [cPair]; push_cast; linarith
  have hB : 1 ≤ (κ : ℚ) / 2 - cPair (P + Q') (Q + P') := by
    simp only [cPair]; push_cast; linarith
  have hw := (GlobalTheory.FockAlg.MinFirst.mem_hwSub _ _ _).1 hf.2.2.2
  rcases a with k₀ | l₀ <;> rcases b with k₁ | l₁
  · exact (hab trivial).elim
  ·
    have hνl : ∀ k : Fin (P + Q'), shiftNu (cPair P' Q') μ (.inl k) =
        (if (k : ℕ) < P then 0 else -((κ : ℚ) / 2 - cPair (P + Q') (Q + P'))) + (if k = k₀ then 1 else 0) := by
      intro k; rw [hnu_l]; simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]; ring
    have hνr : ∀ l : Fin (Q + P'), shiftNu (cPair P' Q') μ (.inr l) =
        (if (l : ℕ) < Q then 0 else -((κ : ℚ) / 2 + cPair (P + Q') (Q + P'))) - (if l = l₁ then 1 else 0) := by
      intro l; rw [hnu_r]; simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]; ring
    have hνr0 : ∀ l, shiftNu (cPair P' Q') μ (.inr l) ≤ 0 := by
      intro l; rw [hνr l]; split_ifs <;> linarith
    have hk0 : (k₀ : ℕ) < P := by
      by_contra hk
      obtain ⟨h1, -⟩ := row_sums hf hα
      have e1 : ∀ k, (|shiftNu (cPair P' Q') μ (.inl k)| + shiftNu (cPair P' Q') μ (.inl k)) / 2 = 0 := by
        intro k
        have : shiftNu (cPair P' Q') μ (.inl k) ≤ 0 := by
          rw [hνl k]
          split_ifs with hc hd hd
          · subst hd; exact absurd hc hk
          · linarith
          · linarith
          · linarith
        rw [abs_of_nonpos this]; ring
      have e2 : ∀ l, (|shiftNu (cPair P' Q') μ (.inr l)| - shiftNu (cPair P' Q') μ (.inr l)) / 2 =
          (if (l : ℕ) < Q then 0 else ((κ : ℚ) / 2 + cPair (P + Q') (Q + P'))) + (if l = l₁ then 1 else 0) := by
        intro l
        rw [abs_of_nonpos (hνr0 l), hνr l]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_congr rfl (fun l _ => e2 l),
        Finset.sum_add_distrib, sum_ite_lt (Q + P') Q (by omega), Finset.sum_ite_eq'] at h1
      simp only [Finset.sum_const_zero, Finset.mem_univ, if_true, Nat.add_sub_cancel_left] at h1
      have : (-1 : ℚ) = 0 := by linear_combination h1
      norm_num at this
    have ht : ∀ β ∈ f.support, ∀ j l, β (.inr j, .inr l) = 0 := by
      intro β hβ j l
      have h := ((col_min hf hβ).2 l).1
      rw [abs_of_nonpos (hνr0 l), show ∀ v : ℚ, (-v + v) / 2 = 0 from fun v => by ring] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h j (Finset.mem_univ _)
      exact_mod_cast this
    have hl0 : Q ≤ (l₁ : ℕ) := by
      by_contra hl
      push Not at hl
      have hE : ∀ l' : Fin (Q + P'), Q ≤ (l' : ℕ) →
          fockAct2 P' Q' (P + Q') (Q + P') (Eab (.inr l₁) (.inr l')) f = 0 := by
        intro l' hl'
        exact hw.2 _ _ (show l₁ < l' from Fin.lt_def.2 (by omega))
      have hz := cauchy_u Q (by omega) f l₁ hl ht hE α hα
      have h := ((col_min hf hα).2 l₁).2
      rw [hνr l₁] at h
      simp only [hz, Nat.cast_zero, Finset.sum_const_zero, if_pos hl, if_pos rfl] at h
      norm_num at h
    rw [casK_lr]
    simp only [hΛ, GlobalTheory.RealLift.lam, if_pos hk0, if_neg (not_lt.2 hl0), cPair]
    have hk' : ((k₀ : ℕ) : ℚ) + 1 ≤ P := by exact_mod_cast hk0
    have hl' : (Q : ℚ) ≤ ((l₁ : ℕ) : ℚ) := by exact_mod_cast hl0
    push_cast
    linarith
  ·
    have hνl : ∀ k : Fin (P + Q'), shiftNu (cPair P' Q') μ (.inl k) =
        (if (k : ℕ) < P then 0 else -((κ : ℚ) / 2 - cPair (P + Q') (Q + P'))) - (if k = k₁ then 1 else 0) := by
      intro k; rw [hnu_l]; simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]; ring
    have hνr : ∀ l : Fin (Q + P'), shiftNu (cPair P' Q') μ (.inr l) =
        (if (l : ℕ) < Q then 0 else -((κ : ℚ) / 2 + cPair (P + Q') (Q + P'))) + (if l = l₀ then 1 else 0) := by
      intro l; rw [hnu_r]; simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]; ring
    have hνl0 : ∀ k, shiftNu (cPair P' Q') μ (.inl k) ≤ 0 := by
      intro k; rw [hνl k]; split_ifs <;> linarith
    have hl0 : (l₀ : ℕ) < Q := by
      by_contra hl
      obtain ⟨-, h1⟩ := row_sums hf hα
      have e1 : ∀ l, (|shiftNu (cPair P' Q') μ (.inr l)| + shiftNu (cPair P' Q') μ (.inr l)) / 2 = 0 := by
        intro l
        have : shiftNu (cPair P' Q') μ (.inr l) ≤ 0 := by
          rw [hνr l]
          split_ifs with hc hd hd
          · subst hd; exact absurd hc hl
          · linarith
          · linarith
          · linarith
        rw [abs_of_nonpos this]; ring
      have e2 : ∀ k, (|shiftNu (cPair P' Q') μ (.inl k)| - shiftNu (cPair P' Q') μ (.inl k)) / 2 =
          (if (k : ℕ) < P then 0 else ((κ : ℚ) / 2 - cPair (P + Q') (Q + P'))) + (if k = k₁ then 1 else 0) := by
        intro k
        rw [abs_of_nonpos (hνl0 k), hνl k]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun l _ => e1 l), Finset.sum_congr rfl (fun k _ => e2 k),
        Finset.sum_add_distrib, sum_ite_lt (P + Q') P (by omega), Finset.sum_ite_eq'] at h1
      simp only [Finset.sum_const_zero, Finset.mem_univ, if_true, Nat.add_sub_cancel_left] at h1
      have : (-1 : ℚ) = 0 := by linear_combination h1
      norm_num at this
    have hs : ∀ β ∈ f.support, ∀ i k, β (.inl i, .inl k) = 0 := by
      intro β hβ i k
      have h := ((col_min hf hβ).1 k).1
      rw [abs_of_nonpos (hνl0 k), show ∀ v : ℚ, (-v + v) / 2 = 0 from fun v => by ring] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h i (Finset.mem_univ _)
      exact_mod_cast this
    have hk0 : P ≤ (k₁ : ℕ) := by
      by_contra hk
      push Not at hk
      have hE : ∀ k' : Fin (P + Q'), P ≤ (k' : ℕ) →
          fockAct2 P' Q' (P + Q') (Q + P') (Eab (.inl k₁) (.inl k')) f = 0 := by
        intro k' hk'
        exact hw.2 _ _ (show k₁ < k' from Fin.lt_def.2 (by omega))
      have hz := cauchy_w P (by omega) f k₁ hk hs hE α hα
      have h := ((col_min hf hα).1 k₁).2
      rw [hνl k₁] at h
      simp only [hz, Nat.cast_zero, Finset.sum_const_zero, if_pos hk, if_pos rfl] at h
      norm_num at h
    rw [casK_rl]
    simp only [hΛ, GlobalTheory.RealLift.lam, if_pos hl0, if_neg (not_lt.2 hk0), cPair]
    have hl' : ((l₀ : ℕ) : ℚ) + 1 ≤ Q := by exact_mod_cast hl0
    have hk' : (P : ℚ) ≤ ((k₁ : ℕ) : ℚ) := by exact_mod_cast hk0
    push_cast
    linarith
  · exact (hab trivial).elim
end GlobalTheory.SteepSmall
example : ∀ (P Q P' Q' R S : ℕ) (κ : ℤ), GlobalTheory.RealLift.Num P Q P' Q' R S κ → ∀ a b : Formalism.BasicNotions.TH.Ix R S, ¬ Formalism.BasicNotions.TH.sameBlock a b → ∀ f : Formalism.BasicNotions.TH.Pol P' Q' R S, GlobalTheory.RealLift.IsHarmVec (-((κ : ℚ) / 2)) (fun c => GlobalTheory.RealLift.addRoot (GlobalTheory.RealLift.lam P Q R S κ) a b c - (κ : ℚ) / 2) f → GlobalTheory.RealLift.casK (GlobalTheory.RealLift.lam P Q R S κ) + ((R + S : ℕ) : ℚ) < GlobalTheory.RealLift.casK (GlobalTheory.RealLift.addRoot (GlobalTheory.RealLift.lam P Q R S κ) a b) :=
  GlobalTheory.SteepSmall.steep_small


