-- Prove2me | Definitions.hex_5e.hex_31.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
-- name    : Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:14:16.207955+00:00
-- url     : https://prove2.me/theorems/5e3104f8-278e-5b73-8eac-6003f2113cdc
-- title:
--   Witt Decomposition Zero Section Embed Eq One
-- statement:
--   Definitions and structural lemmas for Witt Decomposition Zero Section Embed Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/TwistedFlags/WittDecompositionZeroSectionEmbedEqOne.lean

import Mathlib
import Definitions.hex_10.hex_ea.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IsOrthSplit
import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Theorems.hex_9b.hex_d5.Thm_Formalism_BasicNotions_D7_X_posDef
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_3f.hex_5b.Thm_Formalism_BasicNotions_Host_hypOdd
import Theorems.hex_97.hex_06.Thm_Formalism_BasicNotions_Spaces_X_posDef
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_30.hex_60.Thm_Formalism_HN_DualPolygon_dual_dual
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_84.hex_c9.Thm_Formalism_IndefR_Seed_Frm_vecY_repr
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_f9.hex_32.Thm_Formalism_L2_Theta_rank_Y
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_33.Thm_GlobalTheory_DetNorm_IsN_inv
import Theorems.hex_e9.hex_c6.Thm_GlobalTheory_DetNorm_IsN_mul
import Theorems.hex_6a.hex_1e.Thm_GlobalTheory_DetNorm_isN_det
import Theorems.hex_f8.hex_d4.Thm_GlobalTheory_DetNorm_isN_star
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_DetNorm_isNormFromTensorFiniteAdele_levelNormT
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_DetNorm_star_det
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_39.hex_3e.Thm_GlobalTheory_Doubling_isIsomEmb_inl
import Theorems.hex_02.hex_b4.Thm_GlobalTheory_Doubling_isIsomEmb_inr
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_bc.hex_04.Thm_GlobalTheory_FrameComplement_exists_complement
import Theorems.hex_ef.hex_82.Thm_GlobalTheory_FrameComplement_gram_det_ne
import Theorems.hex_96.hex_ac.Thm_GlobalTheory_FrameComplement_hasSignature_of_frame
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_Frames_NonzeroGenerates_exists_pull
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_d7.hex_03.Thm_GlobalTheory_HermAdelicNorm_congr_of_signature_of_adelic_norm
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ce.hex_41.Thm_GlobalTheory_Mem_AdelicGroupFund_rightInvariant_and_exists_fundamentalDomain
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_a7.hex_8c.Thm_GlobalTheory_Mem_Pre_X_posDef
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_Mem_Th_X_posDef
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_MixModel_HypDec_continuous_embed
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nB_jX
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_MixModel_HypDec_nB_mem_NFlag
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclAnisotropic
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
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_MixModel_continuous_mt
import Theorems.hex_4a.hex_22.Thm_GlobalTheory_MixModel_continuous_of_mt
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_MixModel_exists_isCovolOne
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MixModel_mem_ratMx
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_MixModel_mt_injective
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_a6.hex_e7.Thm_GlobalTheory_MixModel_mt_unitary
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_28.hex_17.Thm_GlobalTheory_MixPer_besChar_toBesDat
import Theorems.hex_71.hex_8d.Thm_GlobalTheory_MixPer_exists_blocks
import Theorems.hex_03.hex_04.Thm_GlobalTheory_ModuliChart_exists_pull
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_46.hex_76.Thm_GlobalTheory_NormalFramesLevels_even_iff_odd_c
import Theorems.hex_43.hex_07.Thm_GlobalTheory_NormalFramesLevels_normal_frame_level_conditions_C
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_Per_UnitN_exists_isUnitN
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_PushInv_exists_pull
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_b6.hex_db.Thm_GlobalTheory_StdFrames_conj_eq_star
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_StdFrames_exists_pull
import Theorems.hex_d5.hex_cc.Thm_GlobalTheory_StdFrames_rank_Y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_03.hex_22.Thm_GlobalTheory_exists_normalise_meanSquare_of_cocompact
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_83.hex_48.Thm_P2M_Formalism_BasicNotions_D7_X__posDef_0de340c5ce0c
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
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
import Theorems.hex_b2.hex_2a.Thm_P2M_Formalism_BasicNotions_Spaces_X__posDef_bdf7ba32758c
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mi MeasureTheory NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Doubling
namespace GlobalTheory.CompanionTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem gram_cols (S : HSp D) {a b : ℕ} (M : Matrix (Fin S.rank) (Fin a) D.host.E) (N : Matrix (Fin S.rank) (Fin b) D.host.E)
    (i : Fin a) (l : Fin b) : (Mᴴ * S.gram * N) i l =
      S.hT (S.frame.equivFun.symm fun k => M k i) (S.frame.equivFun.symm fun k => N k l) := by
  simp only [Module.Basis.equivFun_symm_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_smul,
    LinearMap.map_smulₛₗ₂, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    starRingEnd_apply, Finset.sum_mul, Finset.mul_sum, HSpace.gram]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring
theorem col_frameMat (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V) (i : Fin B.rank) :
    (A.frame.equivFun.symm fun k => frameMat A B ι k i) = ι (B.frame i) := by
  simp only [frameMat, LinearMap.toMatrix_apply, Module.Basis.equivFun_symm_apply, Module.Basis.sum_repr]
theorem frameMat_comp (A B C : HSp D) (ι : B.V →ₗ[D.host.E] A.V) (κ : C.V →ₗ[D.host.E] B.V) :
    frameMat A C (ι ∘ₗ κ) = frameMat A B ι * frameMat B C κ := LinearMap.toMatrix_comp _ _ _ _ _
theorem gram_frameMat {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} (h : HSpace.IsIsomEmb B A ι) :
    (frameMat A B ι)ᴴ * A.gram * frameMat A B ι = B.gram := by
  ext i l
  rw [gram_cols, col_frameMat, col_frameMat, h]; rfl
theorem hT_symm_zero (S : HSp D) {x y : S.V} (h : S.hT x y = 0) : S.hT y x = 0 := by
  rw [← S.herm.eq x y, h, map_zero]
theorem exists_piT (D : D7) : ∃ π : D.host.E, star π * π = (D.sp.T : D.host.E) := by
  obtain ⟨π, -, h, -⟩ := D.T_norm D.u₀
  refine ⟨π, ?_⟩
  rw [D.sp_T, ← h, mul_comm, GlobalTheory.StdFrames.conj_eq_star]
def piT (D : D7) : D.host.E := (exists_piT D).choose
theorem star_piT_mul (D : D7) : star (piT D) * piT D = (D.sp.T : D.host.E) := (exists_piT D).choose_spec
theorem T_ne_zero (D : D7) : (D.sp.T : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 D.sp.T_prime.ne_zero
theorem piT_ne_zero (D : D7) : piT D ≠ 0 := fun h => T_ne_zero D (by rw [← star_piT_mul, h, mul_zero])
@[reducible] def lineT (D : D7) (neg : Bool) : HSp D where
  V := Fin 1 → D.host.E
  hT := Examples₂.diagForm 1 fun _ => neg
  herm := Examples₂.diagForm_isSymm 1 _
  nondeg := Examples₂.diagForm_nondeg 1 _
  rank := 1
  rank_eq := Module.finrank_fin_fun _
  frame := (Pi.basisFun D.host.E (Fin 1)).unitsSMul fun _ => Units.mk0 (piT D) (piT_ne_zero D)
  sig := fun _ => if neg then (0, 1) else (1, 0)
  L0 := Examples₂.stdLat 1
  standardTuple_isLattice := Examples₂.stdLat_isLattice 1
  baseLattice_isUnimodular := Examples₂.stdLat_unimod Examples₂.star_isIntegral 1 _
abbrev lineNeg (D : D7) : HSp D := lineT D true
abbrev linePos (D : D7) : HSp D := lineT D false
theorem lineT_gram (neg : Bool) (i l : Fin 1) :
    (lineT D neg).gram i l = if neg then -(D.sp.T : D.host.E) else (D.sp.T : D.host.E) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : l = 0 := Subsingleton.elim _ _
  change Examples₂.diagForm 1 (fun _ => neg) _ _ = _
  rw [Examples₂.diagForm_apply, ← star_piT_mul]
  cases neg <;> simp [Module.Basis.unitsSMul_apply, Examples₂.sgn, Units.smul_def]
theorem linePos_gram (i l : Fin 1) : (linePos D).gram i l = (D.sp.T : D.host.E) := lineT_gram false i l
theorem hasSignature_nat {T : ℕ} (hT : 0 < T) :
    Formalism.UG.HasSignature (Matrix.of fun _ _ : Fin 1 => (T : ℂ)) 1 0 ∧
      Formalism.UG.HasSignature (Matrix.of fun _ _ : Fin 1 => -(T : ℂ)) 0 1 := by
  have h1 : ((√(T : ℝ) : ℝ) : ℂ) * ((√(T : ℝ) : ℝ) : ℂ) = T := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg T)]; simp
  have h2 : ((√(T : ℝ) : ℝ) : ℂ) ≠ 0 := fun h => by
    rw [h, mul_zero] at h1
    exact hT.ne' (by exact_mod_cast h1.symm)
  constructor
  · refine GlobalTheory.FrameComplement.hasSignature_of_frame (by simp) (Matrix.of fun _ _ => ((√(T : ℝ) : ℝ) : ℂ)⁻¹) ?_
    ext (r | r) (s | s)
    · obtain rfl : r = s := Subsingleton.elim _ _
      simp [Matrix.mul_apply, Formalism.UG.Jpq]
      rw [← h1]; field_simp
    · exact s.elim0
    · exact r.elim0
    · exact r.elim0
  · refine GlobalTheory.FrameComplement.hasSignature_of_frame (by simp) (Matrix.of fun _ _ => ((√(T : ℝ) : ℝ) : ℂ)⁻¹) ?_
    ext (r | r) (s | s)
    · exact r.elim0
    · exact r.elim0
    · exact s.elim0
    · obtain rfl : r = s := Subsingleton.elim _ _
      simp [Matrix.mul_apply, Formalism.UG.Jpq]
      rw [← h1]; field_simp
theorem isLineVec_lineT (neg : Bool) : IsLineVec (lineT D neg) fun _ => 1 := by
  refine ⟨rfl, ?_⟩
  have := T_ne_zero D
  cases neg <;> simp [dotProduct, Matrix.mulVec, lineT_gram, this]
def lineMap (neg : Bool) (S : HSp D) (v : S.V) : (lineT D neg).V →ₗ[D.host.E] S.V :=
  (lineT D neg).frame.constr D.host.E fun _ => v
theorem lineMap_frame (neg : Bool) (S : HSp D) (v : S.V) (i : Fin 1) : lineMap neg S v ((lineT D neg).frame i) = v :=
  Module.Basis.constr_basis _ _ _ _
theorem lineMap_apply (neg : Bool) (S : HSp D) (v : S.V) (a : (lineT D neg).V) :
    lineMap neg S v a = (lineT D neg).frame.repr a 0 • v := by
  rw [lineMap, Module.Basis.constr_apply_fintype]
  exact Fin.sum_univ_one _
theorem lineMap_isom {neg : Bool} {S : HSp D} {v : S.V}
    (hv : S.hT v v = if neg then -(D.sp.T : D.host.E) else (D.sp.T : D.host.E)) :
    HSpace.IsIsomEmb (lineT D neg) S (lineMap neg S v) := fun a b => by
  have e : ∀ a : (lineT D neg).V, a = (lineT D neg).frame.repr a 0 • (lineT D neg).frame 0 := fun a => by
    conv_lhs => rw [← (lineT D neg).frame.sum_repr a]
    exact Fin.sum_univ_one _
  rw [lineMap_apply, lineMap_apply]
  conv_rhs => rw [e a, e b]
  simp only [LinearMap.map_smulₛₗ₂, map_smul, hv]
  rw [← lineT_gram neg 0 0]; rfl
theorem exists_topScalar (D : D7) : ∃ l : D.host.E,
    star l * l * (D.sp.X D.R.m).hT D.sp.z D.sp.z = (D.sp.T : D.host.E) := by
  have hr : (D.sp.X D.R.m).rank = D.sp.X'.rank + 1 := by
    have h1 := D.sp.X_rank D.R.m le_rfl
    have h2 := D.sp.X'_rank
    have h3 := D.R.two_le_m
    have h4 : D.R.m * (D.R.t + 1) = D.R.m * D.R.t + D.R.m := by ring
    simp only [Ranks.N, Ranks.rankX', Ranks.r] at h1 h2
    omega
  obtain ⟨b, hb, hd, hs, a, ha, hdet⟩ := GlobalTheory.FrameComplement.exists_complement (p := 1) (q := 0) D.sp.cm.cmUnram.2.1
    D.sp.X' (D.sp.X D.R.m) D.sp.iX' D.sp.iX'_isom hr
    (fun τ => by have := D.sp.X'_sig τ; rwa [D.X'_posDef τ] at this)
    (fun τ => by have := D.sp.X_sig D.R.m τ; rw [D.X_posDef D.R.m le_rfl τ] at this; rw [← hr]; exact this)
  have hX := GlobalTheory.FrameComplement.gram_det_ne D.sp.X'
  have hT0 := T_ne_zero D
  obtain ⟨P, -, hP⟩ := GlobalTheory.HermAdelicNorm.congr_of_signature_of_adelic_norm D.host.F D.host.E D.sp.cm 1
    (Matrix.of fun i l => (D.sp.X D.R.m).hT (b i) (b l)) (Matrix.of fun _ _ => (D.sp.T : D.host.E))
    (Matrix.ext fun i l => (D.sp.X D.R.m).herm.eq _ _) (by ext i l; simp) hd (by simpa using hT0)
    (fun τ => ⟨_, _, hs τ, by
      convert (hasSignature_nat D.sp.T_prime.pos).1 using 1
      ext i l; simp⟩)
    (by
      have h2 := (((GlobalTheory.DetNorm.isN_det (D.sp.X D.R.m)).mul ((GlobalTheory.DetNorm.isN_det D.sp.X').inv
        (GlobalTheory.DetNorm.star_det _))).mul (GlobalTheory.DetNorm.isN_star a⁻¹)).mul ((GlobalTheory.DetNorm.isNormFromTensorFiniteAdele_levelNormT (D := D)).inv (by simp))
      have ha' : star a ≠ 0 := star_ne_zero.2 ha
      have h3 : ∀ x g u : D.host.E, x ≠ 0 → star a * a * x * g * x⁻¹ * (star a⁻¹ * a⁻¹) * u⁻¹ = g / u :=
        fun x g u hx => by rw [star_inv₀, div_eq_mul_inv]; field_simp
      rw [hdet, h3 _ _ _ hX] at h2
      rw [Matrix.det_unique (Matrix.of fun _ _ : Fin 1 => (D.sp.T : D.host.E))]
      exact h2)

  let o : OrthDec (D.sp.X D.R.m) D.sp.X' (linePos D) :=
    { iA := frameMat _ _ D.sp.iX'
      iB := frameMat _ _ (lineMap false _ (P 0 0 • b 0))
      isoA := gram_frameMat D.sp.iX'_isom
      isoB := gram_frameMat (lineMap_isom (by
        have := congrFun (congrFun hP 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply] at this
        simp only [LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, starRingEnd_apply, Bool.false_eq_true, if_false]
        linear_combination this))
      orth := by
        ext i l
        rw [gram_cols, col_frameMat, col_frameMat, lineMap_frame]
        have h0 : (D.sp.X D.R.m).hT (D.sp.iX' (D.sp.X'.frame l)) (P 0 0 • b 0) = 0 := by
          rw [map_smul, hb, smul_zero]
        rw [hT_symm_zero _ h0]; rfl
      rank_add := hr.symm }
  let y : Fin (D.sp.X D.R.m).rank → D.host.E := (D.sp.X D.R.m).frame.equivFun D.sp.z
  let Y : Matrix (Fin (D.sp.X D.R.m).rank) (Fin 1) D.host.E := Matrix.of fun k _ => y k
  have hY : ∀ i, ((D.sp.X D.R.m).frame.equivFun.symm fun k => Y k i) = D.sp.z := fun i =>
    (D.sp.X D.R.m).frame.equivFun.symm_apply_apply _
  have h1 : o.iAᴴ * (D.sp.X D.R.m).gram * Y = 0 := by
    ext i l
    rw [gram_cols, hY, col_frameMat, D.sp.z_orth]; rfl
  have h2 : Y = o.iB * (o.qB * Y) := by
    conv_lhs => rw [← Matrix.one_mul Y, ← o.iA_qA_add]
    rw [Matrix.add_mul, Matrix.mul_assoc, OrthDec.qA, Matrix.mul_assoc _ _ Y, h1, Matrix.mul_zero, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc]
  have h3 : Yᴴ * (D.sp.X D.R.m).gram * Y = (o.qB * Y)ᴴ * (linePos D).gram * (o.qB * Y) := by
    conv_lhs => rw [h2]
    rw [← o.isoB, Matrix.conjTranspose_mul o.iB]
    simp only [Matrix.mul_assoc]
  have h4 := congrFun (congrFun h3 0) 0
  rw [gram_cols, hY] at h4
  simp only [Matrix.mul_apply (M := (o.qB * Y)ᴴ * (linePos D).gram), Matrix.mul_apply (M := (o.qB * Y)ᴴ),
    Fin.sum_univ_one, Matrix.conjTranspose_apply, linePos_gram] at h4
  generalize (o.qB * Y) 0 0 = c at h4
  have hc : c ≠ 0 := fun h => D.sp.z_anis (by rw [h4, h, mul_zero])
  have hc' : star c ≠ 0 := star_ne_zero.2 hc
  refine ⟨c⁻¹, ?_⟩
  rw [h4, star_inv₀]; field_simp
section Hyp
variable {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
def IsFrame0 (T : HSp D) {r : ℕ} (C C' : Matrix (Fin T.rank) (Fin r) D.host.E) (T0 : HSp D)
    (B0 : Matrix (Fin T.rank) (Fin T0.rank) D.host.E) : Prop :=
  IsIsoSub T C ∧
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C' * T.gram * C' = 0 ∧
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C' * T.gram * C = 1 ∧
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * T.gram * B0 = 0 ∧
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C' * T.gram * B0 = 0 ∧
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) B0 * T.gram * B0 = T0.gram ∧
    T.rank = 2 * r + T0.rank
theorem gram_swap_zero {a b : ℕ} {M : Matrix (Fin S.rank) (Fin a) D.host.E} {N : Matrix (Fin S.rank) (Fin b) D.host.E}
    (h : Mᴴ * S.gram * N = 0) : Nᴴ * S.gram * M = 0 := by
  have := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_conjTranspose, conjTranspose_zero,
    ← Matrix.mul_assoc] at this
theorem isFrame0_hyp : IsFrame0 S d.e d.e' S₀ d.i₀ :=
  ⟨isIsoSub_e d, d.e'e', d.e'e, gram_swap_zero d.i₀e, gram_swap_zero d.i₀e', d.iso, by have := d.rank_add; omega⟩
def scaleHyp (y : D.host.E) (hy : y ≠ 0) : HypDec S S₀ ρ where
  e := y • d.e
  e' := (star y)⁻¹ • d.e'
  i₀ := d.i₀
  ee := by rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, d.ee, smul_zero, smul_zero]
  e'e' := by rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, d.e'e', smul_zero, smul_zero]
  e'e := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, d.e'e, smul_smul, star_inv₀, star_star,
      inv_mul_cancel₀ hy, one_smul]
  iso := d.iso
  i₀e := by rw [Matrix.mul_smul, d.i₀e, smul_zero]
  i₀e' := by rw [Matrix.mul_smul, d.i₀e', smul_zero]
  rank_add := d.rank_add
variable (ψ : AddChar (AF D.host.F) ℂ)
theorem psiU_eq_psiFlag {n : GA D S} (hn : n ∈ NFlag S d.e) : psiU ψ S d.e n = psiFlag ψ d n := by
  obtain ⟨T, b, -, h1, -⟩ := exists_blocks d hn
  have key : ∀ v, IsPsiUVal ψ S d.e n v → v = psiFlag ψ d n := by
    rintro v ⟨u, hu, rfl⟩
    have hu' : mt S n ⬝ d.jX = d.jX ⬝ (show Mx D ρ ρ from u) := hu
    rw [psiFlag, blockX, hu', cancel₂ d.pX_jX, Matrix.one_mul]; rfl
  have hex : ∃ v, IsPsiUVal ψ S d.e n v :=
    ⟨_, (1 : Mx D ρ ρ) + T, h1.trans (by rw [Matrix.mul_add, Matrix.mul_one]; rfl), rfl⟩
  rw [psiU, dif_pos hex]
  exact key _ hex.choose_spec
end Hyp
section Zero
variable {S S₀ : HSp D} (d : HypDec S S₀ 0)
theorem matrix_mul_empty_inner {a b : ℕ} (M : Mx D a 0) (N : Mx D 0 b) : M ⬝ N = 0 := by
  ext i l; simp [Matrix.mul_apply]
theorem witt_decomposition_zero_section_embed_eq_one : d.j0 ⬝ d.p0 = 1 := by
  have h := d.sum_eq_one
  rwa [matrix_mul_empty_inner, matrix_mul_empty_inner d.jY, zero_add, add_zero] at h
def emb0Equiv : GA D S₀ ≃* GA D S where
  toFun := d.emb0
  invFun g := ofMat S₀ (d.p0 ⬝ (mt S g ⬝ d.j0)) (by
    have h := d.gA_eq
    rw [matrix_mul_empty_inner (adj d.pY), matrix_mul_empty_inner (adj d.pX), zero_add, add_zero] at h
    rw [adj_mul, adj_mul, Matrix.mul_assoc, Matrix.mul_assoc, cancel₃ h.symm, cancel₃ (mt_unitary S g), d.gram_00])
  left_inv g := mt_injective S₀ (by rw [mt_ofMat, d.wittDecomp_anisotropicEmbedding_inclAnisotropic, cancel₂ d.p0_j0, Matrix.one_mul])
  right_inv g := mt_injective S (by
    rw [← Matrix.mul_one (mt S (d.emb0 _)), ← witt_decomposition_zero_section_embed_eq_one d, ← Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclAnisotropic, mt_ofMat, cancel₂ (witt_decomposition_zero_section_embed_eq_one d),
      Matrix.one_mul, Matrix.mul_assoc, witt_decomposition_zero_section_embed_eq_one, Matrix.mul_one])
  map_mul' := map_mul d.emb0
end Zero
theorem exists_isQuotPair (V : HSp D) : ∃ μ 𝓕, IsQuotPair V μ 𝓕 := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  obtain ⟨-, 𝓕, h⟩ := GlobalTheory.Mem.AdelicGroupFund.rightInvariant_and_exists_fundamentalDomain D V Measure.haar inferInstance
  exact ⟨_, 𝓕, inferInstance, h⟩
def IsUPair (r : ℕ) (μ : Measure (SUp D r)) (𝓕 : Set (SUp D r)) : Prop :=
  μ.IsAddHaarMeasure ∧ IsAddFundamentalDomain (ratSU D r) 𝓕 μ ∧ μ 𝓕 = 1
theorem exists_isUPair (r : ℕ) : ∃ μ 𝓕, IsUPair (D := D) r μ 𝓕 := by
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hKc⟩ := lattice_Mx D r r
  haveI : BorelSpace (Mx D r r) := ⟨rfl⟩
  let p : Mx D r r → SUp D r := fun x => ⟨fun i j => if j ≤ i then 0 else x i j, fun i j h => if_pos h⟩
  have hp : Continuous p := Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
    split_ifs
    · exact continuous_const
    · exact (continuous_apply j).comp (continuous_apply i)) _
  have hpx : ∀ x : SUp D r, p x.1 = x := fun x => Subtype.ext (funext fun i => funext fun j => by
    change (if j ≤ i then 0 else x.1 i j) = x.1 i j
    split_ifs with h
    · exact (x.2 i j h).symm
    · rfl)
  have hcl : IsClosed ((SUp D r : AddSubgroup (Mx D r r)) : Set (Mx D r r)) := by
    have : ((SUp D r : AddSubgroup (Mx D r r)) : Set (Mx D r r)) = {x | (p x).1 = x} :=
      Set.ext fun x => ⟨fun h => congrArg Subtype.val (hpx ⟨x, h⟩), fun h => by
        simp only [Set.mem_ofPred_eq] at h
        rw [← h]; exact (p x).2⟩
    rw [this]
    exact isClosed_eq (continuous_subtype_val.comp hp) continuous_id
  haveI : LocallyCompactSpace (SUp D r) := hcl.locallyCompactSpace
  haveI : SecondCountableTopology (SUp D r) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : DiscreteTopology (ratSU D r) :=
    DiscreteTopology.of_continuous_injective (f := fun γ : ratSU D r => (⟨γ.1.1, γ.2⟩ : GlobalTheory.MixModel.ratMx D r r))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
  refine (GlobalTheory.exists_normalise_meanSquare_of_cocompact (SUp D r) (ratSU D r) (p '' K) (hK.image hp) (fun (x : SUp D r) => ?_)
    (fun _ => 1) continuous_const (fun h => one_ne_zero (congrFun h 0)) (fun _ _ _ => rfl)).1
  obtain ⟨γx, hγx, hK'⟩ := hKc x.1
  obtain ⟨γ, rfl⟩ := mem_ratMx.1 hγx
  refine ⟨p (rat γ), ⟨fun i j => if j ≤ i then 0 else γ i j, ?_⟩, rat γ + x.1, hK', ?_⟩
  · funext i j
    change incA D (if j ≤ i then 0 else γ i j) = if j ≤ i then 0 else incA D (γ i j)
    split_ifs
    · exact map_zero _
    · rfl
  · refine Subtype.ext (funext fun i => funext fun j => ?_)
    change (if j ≤ i then 0 else incA D (γ i j) + x.1 i j) = (if j ≤ i then 0 else incA D (γ i j)) + x.1 i j
    split_ifs with h
    · rw [x.2 i j h, add_zero]
    · rfl
theorem exists_pull {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (hρ : ρ = 0) (μ : Measure (GA D S)) (hμ : μ.IsHaarMeasure) :
    ∃ μ' 𝓕', IsQuotPair S₀ μ' 𝓕' ∧ μ = μ'.map d.emb0 := by
  subst hρ
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D S
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D S₀
  have hc : Continuous (emb0Equiv d).symm :=
    continuous_of_mt S₀ (continuous_const.matrix_mul ((continuous_mt S).matrix_mul continuous_const))
  have h1 : (μ.map (emb0Equiv d).symm).IsHaarMeasure :=
    MulEquiv.isHaarMeasure_map μ (emb0Equiv d).symm hc d.continuous_embed
  obtain ⟨-, 𝓕, h⟩ := GlobalTheory.Mem.AdelicGroupFund.rightInvariant_and_exists_fundamentalDomain D S₀ _ h1
  refine ⟨_, 𝓕, ⟨h1, h⟩, ?_⟩
  rw [Measure.map_map d.continuous_embed.measurable hc.measurable]
  have e : (d.emb0 : GA D S₀ → GA D S) ∘ (emb0Equiv d).symm = id := funext (emb0Equiv d).apply_symm_apply
  rw [e, Measure.map_id]
def rho (D : D7) (j : ℕ) : ℕ := (D.R.m - 1 - j) / 2
theorem rank_Y (j : ℕ) (hj : j < D.R.m) :
    (D.sp.Y j).rank = (D.sp.X j).rank + 2 * rho D j + (if Even j then 1 else 0) := by
  have h1 := D.sp.X_rank j hj.le
  have h2 := D.sp.Y_rank j hj.le
  obtain ⟨a, ha⟩ := D.R.m_even
  have h4 : j * (D.R.t + 1) = j * D.R.t + j := by ring
  simp only [Ranks.N, Ranks.rankY, Ranks.r] at h1 h2
  unfold rho
  split_ifs with he
  · obtain ⟨b, hb⟩ := he; omega
  · rw [Nat.not_even_iff_odd] at he; obtain ⟨b, hb⟩ := he; omega
theorem rho_eq_zero {j : ℕ} (hj : D.R.m ≤ j + 2) : rho D j = 0 := by unfold rho; omega
theorem xi_zero_ne_zero : D.host.xi0 ≠ 0 := GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D
theorem odd_c {j : ℕ} (hj : j < D.R.m) (he : Even j) : (D.R.m - 1 - j) % 2 = 1 :=
  (GlobalTheory.NormalFramesLevels.even_iff_odd_c hj).1 he
structure Frames (D : D7) where
  e : ∀ j : ℕ, ℕ → Fin (D.sp.Y j).rank → D.host.E
  ev : ∀ j : ℕ, ℕ → Fin (D.sp.Y j).rank → D.host.E
  z : ∀ j : ℕ, Fin (D.sp.Y j).rank → D.host.E
  lam : D.host.E
  aux : IsAdaptedVectorSystem e ev z
  lam_norm : star lam * lam * (D.sp.X D.R.m).hT D.sp.z D.sp.z = (D.sp.T : D.host.E)
namespace Frames
variable (F : Frames D)
def colMat (j r : ℕ) : Matrix (Fin (D.sp.Y j).rank) (Fin r) D.host.E := fun k i => F.e j i k
def dualMat (j r : ℕ) : Matrix (Fin (D.sp.Y j).rank) (Fin r) D.host.E := fun k i => F.ev j i k
def srcScal (D : D7) (j : ℕ) : D.host.E := if Even j then 1 else D.host.xi0
theorem srcScal_ne (j : ℕ) : srcScal D j ≠ 0 := by
  unfold srcScal; split_ifs
  · exact one_ne_zero
  · exact xi_zero_ne_zero
def srcMat (j r : ℕ) : Matrix (Fin (D.sp.Y j).rank) (Fin r) D.host.E := srcScal D j • F.colMat j r
def srcDual (j r : ℕ) : Matrix (Fin (D.sp.Y j).rank) (Fin r) D.host.E := (star (srcScal D j))⁻¹ • F.dualMat j r
def skewDual (j r : ℕ) : Matrix (Fin (D.sp.Y j).rank) (Fin r) D.host.E := D.host.xi0⁻¹ • F.dualMat j r
def base (j r : ℕ) : Matrix (Fin (D.sp.Y j).rank) (Fin r) D.host.E :=
  fun k i => if i.1 < rho D j then F.e j i k else F.z j k
def ztop : (D.sp.X D.R.m).V := F.lam • D.sp.z
theorem ztop_norm : (D.sp.X D.R.m).hT F.ztop F.ztop = (D.sp.T : D.host.E) := by
  rw [ztop, map_smul, LinearMap.map_smulₛₗ₂, ← F.lam_norm]
  simp only [smul_eq_mul, starRingEnd_apply]; ring
abbrev V0 (D : D7) (j : ℕ) : HSp D := hsum (D.sp.X j) (lineNeg D)
def embeddingLineSum (j : ℕ) : (V0 D j).V →ₗ[D.host.E] (D.sp.Y j).V :=
  LinearMap.coprod (D.sp.iXY j) (lineMap true (D.sp.Y j) (vecY j (F.z j)))
theorem embedding_line_sum_inl (j : ℕ) : F.embeddingLineSum j ∘ₗ LinearMap.inl D.host.E _ _ = D.sp.iXY j := by
  ext x; simp [embeddingLineSum]
def orthogonalDecompLineSum (D : D7) (j : ℕ) : OrthDec (V0 D j) (D.sp.X j) (lineNeg D) where
  iA := frameMat _ _ (LinearMap.inl D.host.E _ _)
  iB := frameMat _ _ (LinearMap.inr D.host.E _ _)
  isoA := gram_frameMat (isIsomEmb_inl _ _)
  isoB := gram_frameMat (isIsomEmb_inr _ _)
  orth := Matrix.ext fun i l => by
    rw [gram_cols, col_frameMat, col_frameMat]
    change (D.sp.X j).hT 0 _ + (lineNeg D).hT _ 0 = 0
    rw [map_zero, map_zero, LinearMap.zero_apply, add_zero]
  rank_add := rfl
section Rel
variable {j : ℕ} (hj : j < D.R.m)
include hj
theorem hT_X_e {i : ℕ} (hi : i < rho D j) (x : (D.sp.X j).V) : (D.sp.Y j).hT (D.sp.iXY j x) (vecY j (F.e j i)) = 0 := by
  have h := (F.aux j hj).2.2 x i (by unfold rho at hi; omega)
  unfold adaptedVector at h
  rwa [if_pos (show i < (D.R.m - 1 - j) / 2 from hi)] at h
theorem hT_X_ev {i : ℕ} (hi : i < rho D j) (x : (D.sp.X j).V) : (D.sp.Y j).hT (D.sp.iXY j x) (vecY j (F.ev j i)) = 0 := by
  unfold rho at hi
  have h := (F.aux j hj).2.2 x (D.R.m - 1 - j - 1 - i) (by omega)
  unfold adaptedVector at h
  rwa [if_neg (by omega), if_neg (by omega), show D.R.m - 1 - j - 1 - (D.R.m - 1 - j - 1 - i) = i by omega] at h
theorem hT_X_alt (he : Even j) (x : (D.sp.X j).V) : (D.sp.Y j).hT (D.sp.iXY j x) (vecY j (F.z j)) = 0 := by
  have hc := odd_c hj he
  have h := (F.aux j hj).2.2 x ((D.R.m - 1 - j) / 2) (by omega)
  unfold adaptedVector at h
  rwa [if_neg (lt_irrefl _), if_pos ⟨hc, rfl⟩] at h
theorem z_norm (he : Even j) : (D.sp.Y j).hT (vecY j (F.z j)) (vecY j (F.z j)) = -(D.sp.T : D.host.E) :=
  ((F.aux j hj).2.1 (odd_c hj he)).1
theorem embedding_line_sum_orthogonal (he : Even j) {v : (D.sp.Y j).V} (h1 : ∀ x, (D.sp.Y j).hT (D.sp.iXY j x) v = 0)
    (h2 : (D.sp.Y j).hT (vecY j (F.z j)) v = 0) (w : (V0 D j).V) : (D.sp.Y j).hT (F.embeddingLineSum j w) v = 0 := by
  change (D.sp.Y j).hT (D.sp.iXY j w.1 + lineMap true (D.sp.Y j) (vecY j (F.z j)) w.2) v = 0
  rw [map_add, LinearMap.add_apply, h1, lineMap_apply, LinearMap.map_smulₛₗ₂, h2, smul_zero, add_zero]
theorem embedding_line_sum_isometry (he : Even j) : HSpace.IsIsomEmb (V0 D j) (D.sp.Y j) (F.embeddingLineSum j) := fun a b => by
  have h1 : ∀ x c, (D.sp.Y j).hT (D.sp.iXY j x) (lineMap true (D.sp.Y j) (vecY j (F.z j)) c) = 0 := fun x c => by
    rw [lineMap_apply, map_smul, F.hT_X_alt hj he, smul_zero]
  have h2 := lineMap_isom (neg := true) (F.z_norm hj he)
  change (D.sp.Y j).hT (D.sp.iXY j a.1 + lineMap true (D.sp.Y j) (vecY j (F.z j)) a.2)
    (D.sp.iXY j b.1 + lineMap true (D.sp.Y j) (vecY j (F.z j)) b.2) = (D.sp.X j).hT a.1 b.1 + (lineNeg D).hT a.2 b.2
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, hT_symm_zero _ (h1 _ _), D.sp.iXY_isom j hj, h2,
    add_zero, zero_add]
variable {r : ℕ} (hr : r = rho D j)
include hr
theorem col_col : (F.colMat j r)ᴴ * (D.sp.Y j).gram * F.colMat j r = 0 := by
  subst hr
  refine Matrix.ext fun i l => (gram_cols _ _ _ i l).trans ((F.aux j hj).1 i i.2 l l.2).2.1
theorem dual_dual : (F.dualMat j r)ᴴ * (D.sp.Y j).gram * F.dualMat j r = 0 := by
  subst hr
  refine Matrix.ext fun i l => (gram_cols _ _ _ i l).trans ((F.aux j hj).1 i i.2 l l.2).2.2
theorem dual_col : (F.dualMat j r)ᴴ * (D.sp.Y j).gram * F.colMat j r = 1 := by
  subst hr
  refine Matrix.ext fun i l => (gram_cols _ _ _ i l).trans ?_
  refine ((D.sp.Y j).herm.eq _ _).symm.trans ?_
  refine (congrArg (starRingEnd D.host.E) ((F.aux j hj).1 l l.2 i i.2).1).trans ?_
  rw [Matrix.one_apply]
  by_cases h : i = l
  · subst h; simp
  · rw [if_neg h, if_neg fun e => h (Fin.ext e.symm), map_zero]
end Rel
def hypEven {j : ℕ} (hj : j < D.R.m) (he : Even j) {r : ℕ} (hr : r = rho D j) : HypDec (D.sp.Y j) (V0 D j) r where
  e := F.colMat j r
  e' := F.dualMat j r
  i₀ := frameMat _ _ (F.embeddingLineSum j)
  ee := F.col_col hj hr
  e'e' := F.dual_dual hj hr
  e'e := F.dual_col hj hr
  iso := gram_frameMat (F.embedding_line_sum_isometry hj he)
  i₀e := Matrix.ext fun i l => by
    rw [gram_cols, col_frameMat]
    exact F.embedding_line_sum_orthogonal hj he (F.hT_X_e hj (hr ▸ l.2)) (((F.aux j hj).2.1 (odd_c hj he)).2 l (hr ▸ l.2 : l.1 < rho D j)).1 _
  i₀e' := Matrix.ext fun i l => by
    rw [gram_cols, col_frameMat]
    exact F.embedding_line_sum_orthogonal hj he (F.hT_X_ev hj (hr ▸ l.2)) (((F.aux j hj).2.1 (odd_c hj he)).2 l (hr ▸ l.2 : l.1 < rho D j)).2 _
  rank_add := by
    have h := rank_Y j hj
    rw [if_pos he] at h
    change (D.sp.X j).rank + 1 + 2 * r = _
    omega
def hypOdd {j : ℕ} (hj : j < D.R.m) (ho : ¬ Even j) {r : ℕ} (hr : r = rho D j) : HypDec (D.sp.Y j) (D.sp.X j) r where
  e := F.colMat j r
  e' := F.dualMat j r
  i₀ := frameMat _ _ (D.sp.iXY j)
  ee := F.col_col hj hr
  e'e' := F.dual_dual hj hr
  e'e := F.dual_col hj hr
  iso := gram_frameMat (D.sp.iXY_isom j hj)
  i₀e := Matrix.ext fun i l => by
    rw [gram_cols, col_frameMat]
    exact F.hT_X_e hj (hr ▸ l.2) _
  i₀e' := Matrix.ext fun i l => by
    rw [gram_cols, col_frameMat]
    exact F.hT_X_ev hj (hr ▸ l.2) _
  rank_add := by
    have h := rank_Y j hj
    rw [if_neg ho] at h
    omega
def hypSrc {j : ℕ} (hj : j < D.R.m) (ho : ¬ Even j) {r : ℕ} (hr : r = rho D j) : HypDec (D.sp.Y j) (D.sp.X j) r :=
  scaleHyp (F.hypOdd hj ho hr) (srcScal D j) (srcScal_ne j)
def orthTop : OrthDec (D.sp.X D.R.m) D.sp.X' (linePos D) where
  iA := frameMat _ _ D.sp.iX'
  iB := frameMat _ _ (lineMap false _ F.ztop)
  isoA := gram_frameMat D.sp.iX'_isom
  isoB := gram_frameMat (lineMap_isom F.ztop_norm)
  orth := Matrix.ext fun i l => by
    rw [gram_cols, col_frameMat, col_frameMat, lineMap_frame]
    have h0 : (D.sp.X D.R.m).hT (D.sp.iX' (D.sp.X'.frame l)) F.ztop = 0 := by
      rw [ztop, map_smul, D.sp.z_orth, smul_zero]
    exact hT_symm_zero _ h0
  rank_add := by
    have h1 := D.sp.X_rank D.R.m le_rfl
    have h2 := D.sp.X'_rank
    have h3 := D.R.two_le_m
    have h4 : D.R.m * (D.R.t + 1) = D.R.m * D.R.t + D.R.m := by ring
    simp only [Ranks.N, Ranks.rankX', Ranks.r] at h1 h2
    change D.sp.X'.rank + 1 = _
    omega
def hypTop (D : D7) : HypDec (D.sp.Y D.R.m) D.sp.X' 0 where
  e := 0
  e' := 0
  i₀ := frameMat _ _ D.sp.eYm.toLinearMap
  ee := Matrix.ext fun i => i.elim0
  e'e' := Matrix.ext fun i => i.elim0
  e'e := Matrix.ext fun i => i.elim0
  iso := gram_frameMat D.sp.eYm_isom
  i₀e := Matrix.ext fun _ l => l.elim0
  i₀e' := Matrix.ext fun _ l => l.elim0
  rank_add := by rw [D.sp.Y_rank D.R.m le_rfl, D.sp.X'_rank]; rfl
theorem frameMat_iXY (j : ℕ) : frameMat (D.sp.Y j) (D.sp.X j) (D.sp.iXY j) =
    frameMat (D.sp.Y j) (V0 D j) (F.embeddingLineSum j) * (orthogonalDecompLineSum D j).iA := by
  rw [← F.embedding_line_sum_inl j]; exact frameMat_comp _ _ _ _ _
def besDat {j : ℕ} (hj : j < D.R.m) (he : Even j) : BesDat (D.sp.X j) (D.sp.Y j) (D.sp.iXY j) :=
  toBesDat (F.hypEven hj he rfl) (orthogonalDecompLineSum D j) (isLineVec_lineT true) one_ne_zero (D.sp.iXY j) (F.frameMat_iXY j)
theorem isFrame0_even {j : ℕ} (hj : j < D.R.m) (he : Even j) {r : ℕ} (hr : r = rho D j) :
    IsFrame0 (D.sp.Y j) (F.colMat j r) (F.dualMat j r) (V0 D j) (frameMat _ _ (F.embeddingLineSum j)) :=
  isFrame0_hyp (F.hypEven hj he hr)
theorem isFrame0_odd {j : ℕ} (hj : j < D.R.m) (ho : ¬ Even j) {r : ℕ} (hr : r = rho D j) :
    IsFrame0 (D.sp.Y j) (F.colMat j r) (F.dualMat j r) (D.sp.X j) (frameMat _ _ (D.sp.iXY j)) :=
  isFrame0_hyp (F.hypOdd hj ho hr)
def embeddingIntoLineSum (D : D7) (j : ℕ) : GA D (D.sp.X j) →* GA D (V0 D j) := (orthogonalDecompLineSum D j).emb.comp (MonoidHom.inl _ _)
def emb (j : ℕ) : GA D (D.sp.X j) →* GA D (D.sp.Y j) :=
  if hj : j < D.R.m then
    (if he : Even j then embA (F.hypEven hj he rfl) (orthogonalDecompLineSum D j) else (F.hypOdd hj he rfl).emb0)
  else 1
def embYm (D : D7) : GA D D.sp.X' →* GA D (D.sp.Y D.R.m) := (hypTop D).emb0
def embTop : GA D D.sp.X' →* GA D (D.sp.X D.R.m) := F.orthTop.emb.comp (MonoidHom.inl _ _)
abbrev grpN (j : ℕ) : Subgroup (GA D (D.sp.Y j)) := NFlag (D.sp.Y j) (F.colMat j (rho D j))
def grpR (j : ℕ) : Subgroup (GA D (D.sp.Y j)) := F.grpN j ⊔ (F.emb j).range
def psiN (ψ : AddChar (AF D.host.F) ℂ) (j : ℕ) : GA D (D.sp.Y j) → ℂ :=
  if h : j < D.R.m ∧ Even j then besChar ψ (F.besDat h.1 h.2) else psiU ψ (D.sp.Y j) (F.colMat j (rho D j))
section Grp
variable {j : ℕ} (hj : j < D.R.m) (ψ : AddChar (AF D.host.F) ℂ)
include hj
theorem emb_odd (ho : ¬ Even j) : F.emb j = (F.hypOdd hj ho rfl).emb0 := by
  rw [emb, dif_pos hj, dif_neg ho]
theorem psiN_even (he : Even j) : F.psiN ψ j = besChar ψ (F.besDat hj he) := dif_pos ⟨hj, he⟩
omit hj in
theorem psiN_odd (ho : ¬ Even j) : F.psiN ψ j = psiU ψ (D.sp.Y j) (F.colMat j (rho D j)) := dif_neg fun h => ho h.2
theorem psiN_even_eq (he : Even j) {n : GA D (D.sp.Y j)} (hn : n ∈ F.grpN j) :
    F.psiN ψ j n = psiBes ψ (F.hypEven hj he rfl) 1 (vecB (orthogonalDecompLineSum D j) fun _ => 1) n := by
  rw [F.psiN_even hj ψ he]; exact besChar_toBesDat _ _ ψ _ _ _ _ hn
theorem psiN_odd_eq (ho : ¬ Even j) {n : GA D (D.sp.Y j)} (hn : n ∈ F.grpN j) :
    F.psiN ψ j n = psiFlag ψ (F.hypOdd hj ho rfl) n := by
  rw [F.psiN_odd ψ ho]; exact psiU_eq_psiFlag (F.hypOdd hj ho rfl) ψ hn
end Grp
theorem isIsoSub_colMat (j : ℕ) : IsIsoSub (D.sp.Y j) (F.colMat j (rho D j)) := by
  by_cases hj : j < D.R.m
  · by_cases he : Even j
    · exact (F.isFrame0_even hj he rfl).1
    · exact (F.isFrame0_odd hj he rfl).1
  · haveI : IsEmpty (Fin (rho D j)) := by rw [rho_eq_zero (by omega)]; infer_instance
    exact ⟨linearIndependent_empty_type, Matrix.ext fun i => isEmptyElim i⟩
def IsBase : Prop :=
  (∀ i : Fin D.R.rS, vecY 0 (F.e 0 i) = D.sp.hypE i ∧ vecY 0 (F.ev 0 i) = D.sp.hypF i) ∧ vecY 0 (F.z 0) = D.sp.zm
def std (D : D7) : Frames D where
  e := GlobalTheory.NormalFramesLevels.eC D
  ev := GlobalTheory.NormalFramesLevels.evC D
  z := GlobalTheory.NormalFramesLevels.zC D
  lam := (exists_topScalar D).choose
  aux := GlobalTheory.NormalFramesLevels.normal_frame_level_conditions_C
  lam_norm := (exists_topScalar D).choose_spec
theorem std_isBase (D : D7) : (std D).IsBase := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [std, GlobalTheory.NormalFramesLevels.eC, GlobalTheory.NormalFramesLevels.evC, GlobalTheory.NormalFramesLevels.zC,
      Formalism.IndefR.Seed.Frm.vecY_repr, GlobalTheory.NormalFramesLevels.normalFrameVectorSequences, Fin.is_lt, dif_pos, Fin.eta]
def withTop (h : (D.sp.X D.R.m).hT D.sp.z D.sp.z = (D.sp.T : D.host.E)) : Frames D :=
  { F with lam := 1, lam_norm := by rw [star_one, one_mul, one_mul, h] }
instance : Inhabited (Frames D) := ⟨std D⟩
end Frames
structure Meas (F : Frames D) where
  μY : ∀ j, Measure (GA D (D.sp.Y j))
  fdY : ∀ j, Set (GA D (D.sp.Y j))
  μX : ∀ j, Measure (GA D (D.sp.X j))
  fdX : ∀ j, Set (GA D (D.sp.X j))
  μX' : Measure (GA D D.sp.X')
  fdX' : Set (GA D D.sp.X')
  μN : ∀ j, Measure (F.grpN j)
  fdN : ∀ j, Set (F.grpN j)
  μU : ∀ r, Measure (SUp D r)
  fdU : ∀ r, Set (SUp D r)
  μM : ∀ a b, Measure (Mx D a b)
  fdM : ∀ a b, Set (Mx D a b)
  quotY : ∀ j, IsQuotPair (D.sp.Y j) (μY j) (fdY j)
  quotX : ∀ j, IsQuotPair (D.sp.X j) (μX j) (fdX j)
  quotX' : IsQuotPair D.sp.X' μX' fdX'
  unitN : ∀ j, GlobalTheory.Per.IsUnitN (D.sp.Y j) (F.colMat j (rho D j)) (μN j) (fdN j)
  unitU : ∀ r, IsUPair r (μU r) (fdU r)
  unitM : ∀ a b, IsCovolOne (Formalism.IndefR.Eqv.ratMx D a b) (μM a b) (fdM a b)
  tieLast : ∀ j, j + 1 = D.R.m → μY j = (μX j).map (F.emb j)
  tieTop : μY D.R.m = μX'.map (Frames.embYm D)
theorem nonempty_meas (F : Frames D) : Nonempty (Meas F) := by
  choose μY fdY hY using fun j => exists_isQuotPair (D.sp.Y j)
  have hX : ∀ j, ∃ μ 𝓕, IsQuotPair (D.sp.X j) μ 𝓕 ∧ (j + 1 = D.R.m → μY j = μ.map (F.emb j)) := fun j => by
    by_cases h : j + 1 = D.R.m
    · have hj : j < D.R.m := by omega
      have ho : ¬ Even j := fun he => by
        have := D.R.m_even
        rw [← h, Nat.even_add_one] at this
        exact this he
      obtain ⟨μ, 𝓕, h1, h2⟩ := exists_pull (F.hypOdd hj ho rfl) (rho_eq_zero (by omega)) (μY j) (hY j).1
      exact ⟨μ, 𝓕, h1, fun _ => by rw [F.emb_odd hj ho]; exact h2⟩
    · obtain ⟨μ, 𝓕, h1⟩ := exists_isQuotPair (D.sp.X j)
      exact ⟨μ, 𝓕, h1, fun h' => absurd h' h⟩
  choose μX fdX hX1 hX2 using hX
  obtain ⟨μX', fdX', h1, h2⟩ := exists_pull (Frames.hypTop D) rfl (μY D.R.m) (hY D.R.m).1
  choose μN fdN hN using fun j => GlobalTheory.Per.UnitN.exists_isUnitN D (D.sp.Y j) _ _ (F.isIsoSub_colMat j)
  choose μU fdU hU using fun r => exists_isUPair (D := D) r
  choose μM fdM hM using fun a b => exists_isCovolOne D a b
  exact ⟨⟨μY, fdY, μX, fdX, μX', fdX', μN, fdN, μU, fdU, μM, fdM, hY, hX1, h1, hN, hU, hM, hX2, h2⟩⟩
namespace Meas
variable {F : Frames D} (M : Meas F)
def IsCut (j : ℕ) (β : GA D (D.sp.Y j) → ℝ) : Prop :=
  IsCutoffB (D.sp.Y j) (D.sp.X j) (F.colMat j (rho D j)) (F.emb j) (M.μN j) (M.μX j) β
def IsCutFam (β : ∀ j, GA D (D.sp.Y j) → ℝ) : Prop := ∀ j < D.R.m, M.IsCut j (β j)
def quotInt (j : ℕ) (β : GA D (D.sp.Y j) → ℝ) (Φ : GA D (D.sp.Y j) → ℂ) : ℂ := cutInt (D.sp.Y j) (M.μY j) β Φ
def cutMeas (j : ℕ) (β : GA D (D.sp.Y j) → ℝ) : Measure (GA D (D.sp.Y j)) :=
  (M.μY j).withDensity fun g => ENNReal.ofReal (β g)
end Meas
example (D : D7) : (D.sp.Y 0).hT (vecY 0 ((Frames.std D).z 0)) (vecY 0 ((Frames.std D).z 0)) = -(D.sp.T : D.host.E) := by
  rw [(Frames.std_isBase D).2, D.sp.zm_norm]
example (F : Frames D) (ψ : AddChar (AF D.host.F) ℂ) {j : ℕ} (hj : j < D.R.m) (he : Even j)
    (b : Mx D (rho D j) (Frames.V0 D j).rank) : F.psiN ψ j ((F.hypEven hj he rfl).nB b) =
      psiE ψ (ell D (rho D j) ⬝ᵥ b *ᵥ ratV (vecB (Frames.orthogonalDecompLineSum D j) fun _ => 1)) := by
  rw [F.psiN_even_eq hj ψ he ((F.hypEven hj he rfl).nB_mem_NFlag b), psiBes_nB, map_one, one_mul]
example (F : Frames D) (ψ : AddChar (AF D.host.F) ℂ) {j : ℕ} (hj : j < D.R.m) (ho : ¬ Even j)
    (b : Mx D (rho D j) (D.sp.X j).rank) : F.psiN ψ j ((F.hypOdd hj ho rfl).nB b) = 1 := by
  rw [F.psiN_odd_eq hj ψ ho ((F.hypOdd hj ho rfl).nB_mem_NFlag b), psiFlag,
    blockX_of_fix _ ((F.hypOdd hj ho rfl).nB_jX b), upSum_one, psiE_zero]
example (D : D7) : Nonempty (Meas (Frames.std D)) := nonempty_meas _
end GlobalTheory.CompanionTheory.Chain
end


