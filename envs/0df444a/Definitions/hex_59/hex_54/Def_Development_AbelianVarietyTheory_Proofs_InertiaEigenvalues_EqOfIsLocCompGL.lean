-- Prove2me | Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfIsLocCompGL
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfIsLocCompGL
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:23:07.397013+00:00
-- url     : https://prove2.me/theorems/59542a91-03c3-54fd-9974-524c51b399a6
-- title:
--   Eq Of Is Loc Comp GL
-- statement:
--   Definitions and structural lemmas for Eq Of Is Loc Comp GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfIsLocCompGL.lean

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_1c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwasawaDecompositionSmoothNearOneStatement
import Definitions.hex_3c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalSum
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_8d.hex_55.Thm_Formalism_L2_Pj_iwasawa
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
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
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_b7.hex_94.Thm_GlobalTheory_CuspRep_isOpen_stab_of_mem_nhds
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_cc.hex_a0.Thm_GlobalTheory_DiscSpec_fin_mem_indForms
import Theorems.hex_38.hex_9f.Thm_GlobalTheory_Doubling_IsKFinite_translate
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
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_HeightCounting_Blocks_FrobFam_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_63.hex_7e.Thm_GlobalTheory_IwasawaAdelic_infGL_leviEmb
import Theorems.hex_6e.hex_cc.Thm_GlobalTheory_IwasawaAdelic_infGL_mem_unipRad
import Theorems.hex_97.hex_e2.Thm_GlobalTheory_IwasawaAdelic_iwasawa
import Theorems.hex_1f.hex_54.Thm_GlobalTheory_KFinExp_exists_expansion
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_de.Thm_GlobalTheory_LieTensor_infGL_leviEmb
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_ad.hex_7b.Thm_GlobalTheory_LocGL_levelZeroMap_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_9c.hex_e3.Thm_GlobalTheory_RowPar_FrobFam_mul
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_SmGL_coe_mem_unipRad
import Theorems.hex_95.hex_7a.Thm_GlobalTheory_SmGL_exists_levi_mul_unip
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer
import Theorems.hex_1b.hex_08.Thm_GlobalTheory_SmGL_unipRad_le_parab
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_5f.hex_ee.Thm_GlobalTheory_T_iwasawa_decomposition_smooth_near_one
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_64.hex_3a.Thm_GlobalTheory_UnitarySwap_SelfDual_smul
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
import Theorems.hex_e2.hex_fc.Thm_GlobalTheory_WeylGL_IntM_mul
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_b6.hex_2d.Thm_UpperTheory_Reformulated_B_IsOpenStabilizer_isOpen_stab_of_mem_nhds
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
namespace GlobalTheory.DiscSMO
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a c N : ℕ} {n : Fin c → ℕ}
  {π π' : ∀ i, CuspSub E (n i)}
variable (E a) in

def cptFin : Subgroup (GA E a) :=
  (Unitary.toUnits (R := Matrix (Fin a) (Fin a) (Cinf E))).range.comap (Matrix.GeneralLinearGroup.map (pInf E))
theorem mul_mem_cptFin (k : Kinf E a) (g : GL (Fin a) (Af E)) :
    infGL E a (Unitary.toUnits k) * finGL E a g ∈ cptFin E a := ⟨k, by simp⟩
theorem exists_of_mem_cptFin {y : GA E a} (hy : y ∈ cptFin E a) :
    ∃ (k : Kinf E a) (g : GL (Fin a) (Af E)), y = infGL E a (Unitary.toUnits k) * finGL E a g := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, _, by rw [hk]; exact (infGL_mul_finGL y).symm⟩
def prodForm (φ : ∀ i, (π i).V) : (∀ i, GA E (n i)) → ℂ := fun m => ∏ i, (φ i).1.1 (m i)
theorem prodForm_mem (φ : ∀ i, (π i).V) : prodForm φ ∈ tensorForms π := Submodule.subset_span ⟨φ, rfl⟩
structure IsTensorOf (T : ∀ i, (π i).V →ₗ[ℂ] (π' i).V) (Θ : Module.End ℂ ((∀ i, GA E (n i)) → ℂ)) : Prop where
  comm : ∀ i o φ, T i ((π i).op o φ) = (π' i).op o (T i φ)
  prod : ∀ φ, Θ (prodForm φ) = prodForm fun i => T i (φ i)
theorem contDiffAt_tensorForms {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {y₀ : P}
    (b : P → ∀ i, GL (Fin (n i)) (Cinf E)) (hb : ∀ i, ContDiffAt ℝ ∞ (fun y => toL (b y i).val) y₀)
    {F : (∀ i, GA E (n i)) → ℂ} (hF : F ∈ tensorForms π) (m : ∀ i, GA E (n i)) :
    ContDiffAt ℝ ∞ (fun y => F fun i => m i * infGL E (n i) (b y i)) y₀ := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨φ, rfl⟩ := hF
    refine contDiffAt_prod fun i _ => ?_
    have := (contDiffAt_chart (φ i).1.2 (m i) (val_mem_invSet (b y₀ i))).comp y₀ (hb i)
    simpa only [Function.comp_def, chart_val] using this
  | zero => exact contDiffAt_const
  | add F F' _ _ hF hF' => exact hF.add hF'
  | smul z F _ hF => exact contDiffAt_const.mul hF
namespace IsTensorOf
variable {T : ∀ i, (π i).V →ₗ[ℂ] (π' i).V} {Θ : Module.End ℂ ((∀ i, GA E (n i)) → ℂ)}
theorem mem (h : IsTensorOf T Θ) {F : (∀ i, GA E (n i)) → ℂ} (hF : F ∈ tensorForms π) : Θ F ∈ tensorForms π' := by
  refine (Submodule.span_le (p := (tensorForms π').comap Θ)).2 ?_ hF
  rintro _ ⟨φ, rfl⟩
  change Θ (prodForm φ) ∈ tensorForms π'
  rw [h.prod]
  exact prodForm_mem _
theorem translate (h : IsTensorOf T Θ) {x : ∀ i, GA E (n i)} (hx : ∀ i, x i ∈ cptFin E (n i))
    {F : (∀ i, GA E (n i)) → ℂ} (hF : F ∈ tensorForms π) : Θ (fun m => F (m * x)) = fun m => Θ F (m * x) := by
  choose k g e using fun i => exists_of_mem_cptFin (hx i)
  refine (Submodule.span_le (p := LinearMap.eqLocus (Θ * LinearMap.funLeft ℂ ℂ (· * x))
    (LinearMap.funLeft ℂ ℂ (· * x) * Θ))).2 ?_ hF
  rintro _ ⟨φ, rfl⟩
  have key : ∀ {π : ∀ i, CuspSub E (n i)} (φ : ∀ i, (π i).V), (fun m => prodForm φ (m * x)) =
      prodForm fun i => (π i).op (.cpt (k i)) ((π i).op (.fin (g i)) (φ i)) := fun φ => funext fun m =>
    Finset.prod_congr rfl fun i _ => by
      rw [Pi.mul_apply, e, ← mul_assoc]
      rfl
  change Θ (fun m => prodForm φ (m * x)) = fun m => Θ (prodForm φ) (m * x)
  simp only [key, h.prod, h.comm]
end IsTensorOf
theorem leviProj_mem_cptFin (e : (Σ i, Fin (n i)) ≃ Fin N) (p : parab (Ad E) e) (hp : p.1 ∈ cptFin E N) (i : Fin c) :
    leviProj (Ad E) e p i ∈ cptFin E (n i) := by
  obtain ⟨k, hk⟩ := hp
  set y := Matrix.GeneralLinearGroup.map (pInf E) (leviProj (Ad E) e p i) with hy
  have h1 : ∀ a b, y.val a b = k.1 (e ⟨i, a⟩) (e ⟨i, b⟩) := fun a b =>
    (congrArg (fun z : GL (Fin N) (Cinf E) => z.val (e ⟨i, a⟩) (e ⟨i, b⟩)) hk).symm
  have h2 : ∀ a b, (y⁻¹).val a b = star k.1 (e ⟨i, a⟩) (e ⟨i, b⟩) := fun a b => by
    have hk' : (Unitary.toUnits k)⁻¹ = Matrix.GeneralLinearGroup.map (pInf E) (p⁻¹).1 := by
      rw [hk, ← map_inv]; rfl
    rw [hy, ← map_inv, ← Pi.inv_apply, ← map_inv]
    exact (congrArg (fun z : GL (Fin N) (Cinf E) => z.val (e ⟨i, a⟩) (e ⟨i, b⟩)) hk').symm
  have h3 : star y.val = (y⁻¹).val := by
    ext a b : 2
    rw [h2, Matrix.star_apply, Matrix.star_apply, h1]
  exact ⟨⟨y.val, by rw [h3, Units.inv_mul], by rw [h3, Units.mul_inv]⟩, Units.ext rfl⟩
variable {h : ∑ i, n i = N}
variable (h) in

def res (y : GA E N) : (GA E N → ℂ) →ₗ[ℂ] ((∀ i, GA E (n i)) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun m => leviEmb (Ad E) (stdBlocks n h) m * y
theorem res_mem {φ : Sm E N} (hφ : φ ∈ indForms h π) {y : GA E N} (hy : y ∈ cptFin E N) :
    res h y φ.1 ∈ tensorForms π := by
  obtain ⟨k, g, rfl⟩ := exists_of_mem_cptFin hy
  exact hφ.2.2.2 k g
theorem cpt_mem_indForms {φ : Sm E N} (hφ : φ ∈ indForms h π) (k : Kinf E N) : cptRep E N k φ ∈ indForms h π := by
  refine ⟨fun u hu g => ?_, ?_, ?_, fun k' g => ?_⟩
  · change φ.1 (u * g * _) = φ.1 (g * _)
    rw [mul_assoc, hφ.1 u hu]
  · have ho : IsOpen {x | finRep E N x φ = φ} := hφ.2.1
    refine isOpen_stab_of_mem_nhds _ _ (Filter.mem_of_superset (ho.mem_nhds (by simp)) fun x hx => ?_)
    have hx' : finRep E N x φ = φ := hx
    refine Subtype.ext (funext fun g => ?_)
    have := congrArg (fun ψ : Sm E N => ψ.1 (g * infGL E N (Unitary.toUnits k))) hx'
    change φ.1 (g * infGL E N _ * finGL E N x) = _ at this
    change φ.1 (g * finGL E N x * infGL E N _) = _
    rw [mul_assoc, ← infGL_comm, ← mul_assoc]
    exact this
  · have hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E N k φ)) := hφ.2.2.1
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun k => cptRep E N k φ))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k', rfl⟩
    exact Submodule.subset_span ⟨k' * k, by simp only [map_mul]; rfl⟩
  · have := res_mem hφ (mul_mem (mul_mem_cptFin k' g) (mul_mem_cptFin k 1))
    convert this using 2 with m
    change φ.1 (_ * infGL E N _) = φ.1 _
    simp only [map_one, mul_one, mul_assoc]
theorem rt_mem_indForms {φ : Sm E N} (hφ : φ ∈ indForms h π) {y : GA E N} (hy : y ∈ cptFin E N) :
    rt E N y φ ∈ indForms h π := by
  obtain ⟨k, g, rfl⟩ := exists_of_mem_cptFin hy
  rw [map_mul]
  exact cpt_mem_indForms (fin_mem_indForms hφ g) k
variable (h) in
theorem exists_iw (x : GA E N) : ∃ q : (∀ i, GA E (n i)) × GA E N, q.2 ∈ cptFin E N ∧
    ∃ u ∈ unipRad (Ad E) (stdBlocks n h), x = u * leviEmb (Ad E) (stdBlocks n h) q.1 * q.2 := by
  obtain ⟨u, hu, m, k, g, e⟩ := GlobalTheory.IwasawaAdelic.iwasawa E n h x
  exact ⟨(m, _), mul_mem_cptFin k g, u, hu, e⟩
variable (h) in

def indOp (Θ : Module.End ℂ ((∀ i, GA E (n i)) → ℂ)) : Module.End ℂ (GA E N → ℂ) :=
  LinearMap.pi fun x => LinearMap.proj (exists_iw h x).choose.1 ∘ₗ Θ ∘ₗ res h (exists_iw h x).choose.2
namespace IsTensorOf
variable {T : ∀ i, (π i).V →ₗ[ℂ] (π' i).V} {Θ : Module.End ℂ ((∀ i, GA E (n i)) → ℂ)}
theorem indOp_apply (H : IsTensorOf T Θ) {φ : Sm E N} (hφ : φ ∈ indForms h π) {u y : GA E N}
    (hu : u ∈ unipRad (Ad E) (stdBlocks n h)) (hy : y ∈ cptFin E N) (m : ∀ i, GA E (n i)) :
    indOp h Θ φ.1 (u * leviEmb (Ad E) (stdBlocks n h) m * y) = Θ (res h y φ.1) m := by
  set x := u * leviEmb (Ad E) (stdBlocks n h) m * y with hx
  obtain ⟨hy', u', hu', e'⟩ := (exists_iw h x).choose_spec
  change Θ (res h (exists_iw h x).choose.2 φ.1) (exists_iw h x).choose.1 = _
  generalize (exists_iw h x).choose = q at hy' e'
  obtain ⟨m', y'⟩ := q
  simp only at hy' e' ⊢
  let e := stdBlocks n h
  let U : parab (Ad E) e := ⟨u, unipRad_le_parab _ _ hu⟩
  let U' : parab (Ad E) e := ⟨u', unipRad_le_parab _ _ hu'⟩
  let M : parab (Ad E) e := ⟨_, leviEmb_mem_parab _ e m⟩
  let M' : parab (Ad E) e := ⟨_, leviEmb_mem_parab _ e m'⟩
  let p := (U' * M')⁻¹ * (U * M)
  have hp : p.1 = y' * y⁻¹ := by
    change (u' * leviEmb (Ad E) e m')⁻¹ * (u * leviEmb (Ad E) e m) = _
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact e'
  have hl : leviProj (Ad E) e p = m'⁻¹ * m := by
    simp only [p, map_mul, map_inv, (coe_mem_unipRad _ U).1 hu, (coe_mem_unipRad _ U').1 hu', M, M', leviProj_leviEmb, one_mul]
  obtain ⟨v, hv, ev⟩ := exists_levi_mul_unip _ e p
  have hm : ∀ i, (m'⁻¹ * m) i ∈ cptFin E (n i) := fun i =>
    hl ▸ leviProj_mem_cptFin e p (hp ▸ mul_mem hy' (inv_mem hy)) i
  have hr : res h y' φ.1 = fun z => res h y φ.1 (z * (m'⁻¹ * m)) := funext fun z => by
    change φ.1 (leviEmb _ e z * y') = φ.1 (leviEmb _ e _ * y)
    set L := leviEmb (Ad E) e (z * (m'⁻¹ * m)) with hL
    have hv' := (Subgroup.mem_normalizer_iff.1 (leviEmb_mem_normalizer _ e (z * (m'⁻¹ * m))) v).1 hv
    rw [← hφ.1 _ hv' (L * y), ← hL]
    rw [hp, hl, mul_inv_eq_iff_eq_mul] at ev
    rw [ev, mul_assoc (L * v), inv_mul_cancel_left, hL, map_mul _ z]
    simp only [mul_assoc]
  rw [hr, H.translate hm (res_mem hφ hy)]
  simp
theorem indOp_left (H : IsTensorOf T Θ) {φ : Sm E N} (hφ : φ ∈ indForms h π) {u : GA E N}
    (hu : u ∈ unipRad (Ad E) (stdBlocks n h)) (x : GA E N) : indOp h Θ φ.1 (u * x) = indOp h Θ φ.1 x := by
  obtain ⟨⟨m, y⟩, hy, v, hv, rfl⟩ := exists_iw h x
  rw [← mul_assoc, ← mul_assoc, H.indOp_apply hφ (mul_mem hu hv) hy, H.indOp_apply hφ hv hy]
theorem indOp_rt (H : IsTensorOf T Θ) {φ : Sm E N} (hφ : φ ∈ indForms h π) {z : GA E N} (hz : z ∈ cptFin E N)
    (x : GA E N) : indOp h Θ (rt E N z φ).1 x = indOp h Θ φ.1 (x * z) := by
  obtain ⟨⟨m, y⟩, hy, v, hv, rfl⟩ := exists_iw h x
  rw [mul_assoc _ y, H.indOp_apply hφ hv (mul_mem hy hz), H.indOp_apply (rt_mem_indForms hφ hz) hv hy]
  exact congrFun (congrArg Θ (funext fun m => congrArg φ.1 (mul_assoc _ _ _))) m
end IsTensorOf
theorem mem_Sm_of_one {f : GA E a → ℂ} (hf : ∀ g, ContDiffAt ℝ ∞ (chart f g) (oneL E a)) : f ∈ Sm E a := by
  rintro g x ⟨y, hy⟩
  obtain rfl : x = toL y.val := hy.symm
  have e : chart f g = chart f (g * infGL E a y) ∘ lmul (toL (y⁻¹).val) := by
    rw [← chart_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have e1 : lmul (toL (y⁻¹).val) (toL y.val) = oneL E a := y.inv_mul
  rw [e]
  refine (ContDiffAt.comp _ ?_ (lmul (toL (y⁻¹).val)).contDiff.contDiffAt).contDiffWithinAt
  rw [e1]
  exact hf _
theorem contDiffAt_chart_mul {f : GA E a → ℂ} {g : GA E a} {y : GL (Fin a) (Cinf E)}
    (hf : ContDiffAt ℝ ∞ (chart (fun x => f (x * infGL E a y)) g) (oneL E a)) :
    ContDiffAt ℝ ∞ (chart f (g * infGL E a y)) (oneL E a) := by
  have e : chart f g = chart (fun x => f (x * infGL E a y)) g ∘ rmul (toL (y⁻¹).val) := by
    rw [← chart_rt_inf]
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have e1 : rmul (toL (y⁻¹).val) (toL y.val) = oneL E a := y.mul_inv
  have e2 : lmul (toL y.val) (oneL E a) = toL y.val := mul_one y.val
  rw [chart_mul, e]
  refine ContDiffAt.comp _ ?_ (lmul (toL y.val)).contDiff.contDiffAt
  rw [e2]
  refine ContDiffAt.comp _ ?_ (rmul (toL (y⁻¹).val)).contDiff.contDiffAt
  rw [e1]
  exact hf
variable (h) in

theorem exists_expansion {φ : Sm E N} (hφ : φ ∈ indForms h π) :
    ∃ (r : ℕ) (F : Fin r → (∀ i, GA E (n i)) → ℂ) (C : Fin r → Lie E N → ℂ) (b : Lie E N → ∀ i, GL (Fin (n i)) (Cinf E)),
      (∀ j, F j ∈ tensorForms π) ∧ (∀ j, ContDiffAt ℝ ∞ (C j) (oneL E N)) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun y => toL (b y i).val) (oneL E N)) ∧ b (oneL E N) = 1 ∧
      ∀ {π' : ∀ i, CuspSub E (n i)} {T : ∀ i, (π i).V →ₗ[ℂ] (π' i).V} {Θ : Module.End ℂ ((∀ i, GA E (n i)) → ℂ)},
        IsTensorOf T Θ → ∀ m, chart (indOp h Θ φ.1) (leviEmb (Ad E) (stdBlocks n h) m) =ᶠ[nhds (oneL E N)]
          fun y => ∑ j, C j y * Θ (F j) fun i => m i * infGL E (n i) (b y i) := by
  obtain ⟨p, k, hp, hk, hp1, hk1, hpk⟩ := GlobalTheory.T.iwasawa_decomposition_smooth_near_one E n (stdBlocks n h)
  obtain ⟨r, ψ, C, hψ, hC, e⟩ := GlobalTheory.KFinExp.exists_expansion E N φ hφ.2.2.1
  have hψ' : ∀ j, ψ j ∈ indForms h π := fun j => Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact cpt_mem_indForms hφ k) (hψ j)
  refine ⟨r, fun j => res h 1 (ψ j).1, fun j y => C j (toL (k y).1), fun y => leviProj _ _ (p y),
    fun j => res_mem (hψ' j) (one_mem _), fun j => ContDiffAt.comp _ (by rw [hk1]; exact hC j) hk, fun i =>
      contDiffAt_pi.2 fun s => contDiffAt_pi.2 fun t => contDiffAt_pi.1 (contDiffAt_pi.1 hp _) _,
    by simp only [hp1, map_one], fun H m => ?_⟩
  filter_upwards [hpk] with y hy
  obtain ⟨u, hu, eu⟩ := exists_levi_mul_unip _ _ (p y)
  have hy' : y = toL ((p y).1 * Unitary.toUnits (k y)).val := hy
  have hky : infGL E N (Unitary.toUnits (k y)) ∈ cptFin E N := by simpa using mul_mem_cptFin (k y) 1
  set L := leviEmb (Ad E) (stdBlocks n h) fun i => m i * infGL E (n i) (leviProj _ _ (p y) i) with hL
  have hu' := (Subgroup.mem_normalizer_iff.1 (leviEmb_mem_normalizer _ _ _) _).1
    (GlobalTheory.IwasawaAdelic.infGL_mem_unipRad E n h u hu) |> (hL ▸ ·)
  have ex : leviEmb (Ad E) (stdBlocks n h) m * infGL E N ((p y).1 * Unitary.toUnits (k y)) =
      L * infGL E N u * L⁻¹ * L * infGL E N (Unitary.toUnits (k y)) := by
    rw [inv_mul_cancel_right, map_mul]
    conv_lhs => rw [eu]
    rw [map_mul, GlobalTheory.LieTensor.infGL_leviEmb, ← mul_assoc, ← mul_assoc, ← map_mul]
    rfl
  have er : res h (infGL E N (Unitary.toUnits (k y))) φ.1 = ∑ j, C j (toL (k y).1) • res h 1 (ψ j).1 := by
    have : res h (infGL E N (Unitary.toUnits (k y))) φ.1 = res h 1 (cptRep E N (k y) φ).1 :=
      funext fun m => congrArg (fun z => φ.1 (z * infGL E N (Unitary.toUnits (k y)))) (mul_one _).symm
    rw [this, e]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
  conv_lhs => rw [hy', chart_val, ex, hL, H.indOp_apply hφ hu' hky, er]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
namespace IsTensorOf
variable {T : ∀ i, (π i).V →ₗ[ℂ] (π' i).V} {Θ : Module.End ℂ ((∀ i, GA E (n i)) → ℂ)}
theorem indOp_mem_Sm (H : IsTensorOf T Θ) {φ : Sm E N} (hφ : φ ∈ indForms h π) : indOp h Θ φ.1 ∈ Sm E N := by
  have key : ∀ {φ : Sm E N}, φ ∈ indForms h π → ∀ m,
      ContDiffAt ℝ ∞ (chart (indOp h Θ φ.1) (leviEmb (Ad E) (stdBlocks n h) m)) (oneL E N) := fun hφ m => by
    obtain ⟨r, F, C, b, hF, hC, hb, -, e⟩ := exists_expansion h hφ
    exact ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun j _ =>
      (hC j).mul (contDiffAt_tensorForms b hb (H.mem (hF j)) m)) (e H m)
  refine mem_Sm_of_one fun x => ?_
  obtain ⟨⟨m, y⟩, hy, v, hv, rfl⟩ := exists_iw h x
  obtain ⟨k, g, e⟩ := exists_of_mem_cptFin hy
  simp only at e ⊢
  rw [e, infGL_comm, ← mul_assoc]
  refine contDiffAt_chart_mul ?_
  rw [← chart_rt_fin]
  convert key (rt_mem_indForms hφ hy) m using 1
  funext z
  simp only [chart, H.indOp_rt hφ hy]
  simp only [mul_assoc, H.indOp_left hφ hv, e]
  rw [← infGL_comm (Unitary.toUnits k) g]
variable (h) in

def indMap (H : IsTensorOf T Θ) : indForms h π →ₗ[ℂ] Sm E N :=
  (indOp h Θ ∘ₗ (Sm E N).subtype ∘ₗ (indForms h π).subtype).codRestrict _ fun φ => H.indOp_mem_Sm φ.2
end IsTensorOf
end GlobalTheory.DiscSMO
end


