-- Prove2me | Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:36:49.694944+00:00
-- url     : https://prove2.me/theorems/249e2016-7e0d-5981-bef2-8e83fbfe8e1b
-- title:
--   Gen Sub Hw Of Surjective
-- statement:
--   Definitions and structural lemmas for Gen Sub Hw Of Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenSubHwOfSurjective.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_6c.hex_b6.Thm_GlobalTheory_Cont_HolValueAt_comp_add
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_Cont_HolValueAt_unique
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_28.hex_28.Thm_GlobalTheory_Cont_IsExtAt_comp_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_Eis_EisCoeffAt_unique
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_Eis_EisValueAt_unique
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_Eis_ZetaCoeffAt_unique
import Theorems.hex_65.hex_b6.Thm_GlobalTheory_Eis_ZetaValueAt_unique
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_49.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_IsCompletedL_unique
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_c8.Thm_GlobalTheory_Mem_InfGroup_conj_unitary
import Theorems.hex_4c.hex_81.Thm_GlobalTheory_Mem_PartialZeta_im_ne_zero
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_a6.hex_f7.Thm_GlobalTheory_Mem_VolExists_infEmb_tmul
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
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
import Theorems.hex_e4.hex_63.Thm_GlobalTheory_MixedSignature_conj_unitary
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_14.hex_32.Thm_GlobalTheory_Published_FlathFactorisation_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_63.hex_ea.Thm_GlobalTheory_RealLift_OneParam_at_add
import Theorems.hex_2b.hex_6c.Thm_GlobalTheory_RealLift_OneParam_at_liftM
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_RealLift_OneParam_at_map_cA
import Theorems.hex_5b.hex_95.Thm_GlobalTheory_RealLift_OneParam_at_mul_left
import Theorems.hex_0e.hex_8f.Thm_GlobalTheory_RealLift_OneParam_at_mul_right
import Theorems.hex_41.hex_9c.Thm_GlobalTheory_RealLift_OneParam_at_sub
import Theorems.hex_fc.hex_fd.Thm_GlobalTheory_RealLift_OneParam_at_transpose
import Theorems.hex_85.hex_82.Thm_GlobalTheory_RealLift_OneParam_conj_add
import Theorems.hex_72.hex_d3.Thm_GlobalTheory_RealLift_OneParam_conj_unitary
import Theorems.hex_e5.hex_c1.Thm_GlobalTheory_RealLift_OneParam_conj_zero
import Theorems.hex_3b.hex_9f.Thm_GlobalTheory_RealLift_OneParam_continuous_exp_smul
import Theorems.hex_a0.hex_54.Thm_GlobalTheory_RealLift_OneParam_continuous_liftM
import Theorems.hex_cb.hex_28.Thm_GlobalTheory_RealLift_OneParam_eq_of_at
import Theorems.hex_55.hex_23.Thm_GlobalTheory_RealLift_OneParam_exists_moved
import Theorems.hex_a0.hex_d6.Thm_GlobalTheory_RealLift_OneParam_frame_inv
import Theorems.hex_bb.hex_fa.Thm_GlobalTheory_RealLift_OneParam_im_ne_zero
import Theorems.hex_ad.hex_69.Thm_GlobalTheory_RealLift_OneParam_liftM_map
import Theorems.hex_6a.hex_5a.Thm_GlobalTheory_RealLift_OneParam_piInf_cA
import Theorems.hex_5d.hex_c9.Thm_GlobalTheory_RealPar_DerivedAdjoint_adjZ_add
import Theorems.hex_a8.hex_25.Thm_GlobalTheory_RealPar_DerivedAdjoint_adjZ_adjZ
import Theorems.hex_49.hex_a9.Thm_GlobalTheory_RealPar_DerivedAdjoint_adjZ_smul
import Theorems.hex_af.hex_d5.Thm_GlobalTheory_RealPar_DerivedAdjoint_adjZ_sub
import Theorems.hex_e4.hex_85.Thm_GlobalTheory_RealPar_DerivedAdjoint_mem_upq_of_adjZ
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_35.hex_34.Thm_GlobalTheory_SmallThetaModules_exists_lift
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_ToricDenom_IsClassTerm_unique
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_4e.hex_0b.Thm_GlobalTheory_UnitaryLift_conj_unitary
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_0c.hex_c3.Thm_GlobalTheory_VolPairExists_conj_unitary
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl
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
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.RealK
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK.DescB
section Alg
variable {R S : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def isoPart (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (Λ : Ix R S → ℚ) : Submodule ℂ V :=
  sInf {N | hwSub act Λ ≤ N ∧ KStable act N}
theorem mem_wtSub {act : Mat R S →ₗ[ℂ] Module.End ℂ V} {μ : Ix R S → ℚ} {v : V} :
    v ∈ wtSub act μ ↔ ∀ a, act (Eab a a) v = (μ a : ℂ) • v := by
  simp [wtSub, Submodule.mem_iInf, sub_eq_zero]
theorem mem_hwSub {act : Mat R S →ₗ[ℂ] Module.End ℂ V} {μ : Ix R S → ℚ} {v : V} :
    v ∈ hwSub act μ ↔ (∀ a, act (Eab a a) v = (μ a : ℂ) • v) ∧ ∀ a b, posC a b → act (Eab a b) v = 0 := by
  simp [hwSub, mem_wtSub, Submodule.mem_iInf]
theorem hwSub_le_isoPart (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (Λ : Ix R S → ℚ) : hwSub act Λ ≤ isoPart act Λ :=
  le_sInf fun _ h => h.1
theorem subset_genSub (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (T : Set V) : T ⊆ genSub act T :=
  fun _ hv => Submodule.mem_sInf.2 fun _ hN => hN.1 hv
theorem act_mem_genSub (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (T : Set V) (Z : Mat R S) {v : V} (hv : v ∈ genSub act T) :
    act Z v ∈ genSub act T :=
  Submodule.mem_sInf.2 fun N hN => hN.2 Z _ (Submodule.mem_sInf.1 hv N hN)
theorem genSub_le {act : Mat R S →ₗ[ℂ] Module.End ℂ V} {T : Set V} {N : Submodule ℂ V} (hT : T ⊆ N)
    (hN : ∀ Z, ∀ y ∈ N, act Z y ∈ N) : genSub act T ≤ N := sInf_le ⟨hT, hN⟩
theorem genSub_isoPart (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (Λ : Ix R S → ℚ) :
    genSub act (isoPart act Λ) = genSub act (hwSub act Λ) :=
  le_antisymm (genSub_le (sInf_le (a := genSub act (hwSub act Λ))
      ⟨subset_genSub act _, fun X _ _ h => act_mem_genSub act _ X h⟩) fun Z _ h => act_mem_genSub act _ Z h)
    (genSub_le (fun _ h => subset_genSub act _ (hwSub_le_isoPart act Λ h)) fun Z _ h => act_mem_genSub act _ Z h)
variable {a : Mat R S →ₗ[ℂ] Module.End ℂ V} {b : Mat R S →ₗ[ℂ] Module.End ℂ W} {π : V →ₗ[ℂ] W}
theorem map_mem_wtSub (h : ∀ X v, b X (π v) = π (a X v)) {μ : Ix R S → ℚ} {v : V} (hv : v ∈ wtSub a μ) :
    π v ∈ wtSub b μ := mem_wtSub.2 fun c => by rw [h, mem_wtSub.1 hv c, map_smul]
theorem map_mem_hwSub (h : ∀ X v, b X (π v) = π (a X v)) {μ : Ix R S → ℚ} {v : V} (hv : v ∈ hwSub a μ) :
    π v ∈ hwSub b μ :=
  mem_hwSub.2 ⟨fun c => by rw [h, (mem_hwSub.1 hv).1 c, map_smul],
    fun c d hcd => by rw [h, (mem_hwSub.1 hv).2 c d hcd, map_zero]⟩
theorem genSub_hw_of_surjective (hπ : Function.Surjective π) (h : ∀ X v, b X (π v) = π (a X v)) {Λ : Ix R S → ℚ}
    (hg : genSub a (hwSub a Λ) = ⊤) : genSub b (hwSub b Λ) = ⊤ := by
  have : genSub a (hwSub a Λ) ≤ (genSub b (hwSub b Λ)).comap π :=
    genSub_le (fun v hv => subset_genSub b _ (map_mem_hwSub h hv)) fun Z y hy => by
      rw [Submodule.mem_comap, ← h]; exact act_mem_genSub b _ Z hy
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨v, rfl⟩ := hπ y
  exact this (hg ▸ Submodule.mem_top)
theorem exists_upq_add (Z : Mat R S) : ∃ X ∈ upq R S, ∃ Y ∈ upq R S, Z = X + Complex.I • Y := by
  open GlobalTheory.RealPar.DerivedAdjoint in
  refine ⟨(1 / 2 : ℂ) • (Z - adjZ Z), mem_upq_of_adjZ ?_, (-Complex.I / 2) • (Z + adjZ Z), mem_upq_of_adjZ ?_, ?_⟩
  · rw [adjZ_smul, adjZ_sub, adjZ_adjZ, show star (1 / 2 : ℂ) = 1 / 2 by simp]
    module
  · rw [adjZ_smul, adjZ_add, adjZ_adjZ, show star (-Complex.I / 2) = Complex.I / 2 by simp]
    module
  · rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]]
    module
end Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n R S : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
def rT (h : UA σ J) : (UA σ J → ℂ) →ₗ[ℂ] (UA σ J → ℂ) := LinearMap.funLeft ℂ ℂ (· * h)
@[simp] theorem rT_apply (h : UA σ J) (f : UA σ J → ℂ) (g : UA σ J) : rT h f g = f (g * h) := rfl
def cmp {w : InfinitePlace F} (τ : EmbOver E w) (g : UA σ J) : Matrix (Fin n) (Fin n) ℂ := (mat g).map (piInf τ)
theorem cmp_mul {w : InfinitePlace F} (τ : EmbOver E w) (g h : UA σ J) : cmp τ (g * h) = cmp τ g * cmp τ h :=
  Matrix.map_mul
theorem cmp_one {w : InfinitePlace F} (τ : EmbOver E w) : cmp τ (1 : UA σ J) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
def herm (J : Matrix (Fin n) (Fin n) E) {w : InfinitePlace F} (τ : EmbOver E w) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • J.map τ.1
theorem incM_map {m k : Type} (A : Matrix m k E) {w : InfinitePlace F} (τ : EmbOver E w) :
    (incM F A).map (piInf τ) = A.map τ.1 := by
  ext i j
  simp [incM, piInf, compInf, inclR, infEmb_tmul]
variable (τ : ∀ w : InfinitePlace F, EmbOver E w) (w : InfinitePlace F)
variable (σ J) in

def GAt : Set (UA σ J) := {g | At (evI F) (mat g - 1) ∧ ∀ w', w' ≠ w → cmp (τ w') g = 1}
variable (σ J) in

def LinesAt : Set (Multiplicative ℝ →* UA σ J) := {γ | Continuous γ ∧ ∀ t, γ t ∈ GAt σ J τ w}
def HasRDer (γ : Multiplicative ℝ →* UA σ J) (f f' : UA σ J → ℂ) : Prop :=
  ∀ g, HasDerivAt (fun t : ℝ => f (g * γ (Multiplicative.ofAdd t))) (f' g) 0
variable (σ J) in

def SmoothAt (f : UA σ J → ℂ) : Prop :=
  ∃ T : Submodule ℂ (UA σ J → ℂ), f ∈ T ∧ ∀ φ ∈ T, ∀ γ ∈ LinesAt σ J τ w, ∃ φ' ∈ T, HasRDer γ φ φ'
variable {w} in

def IsGenAt (τ : EmbOver E w) (C : Matrix (Fin n) (Ix R S) ℂ) (γ : Multiplicative ℝ →* UA σ J) (X : Mat R S) : Prop :=
  ∀ t : ℝ, cmp τ (γ (Multiplicative.ofAdd t)) * C = C * NormedSpace.exp (t • X)
variable (σ) in

def KAt (Y : Spc F E n) : Set (UA σ Y.J) := {k | k ∈ GAt σ Y.J τ w ∧ Commute (cmp (τ w) k) (Y.θ w)}
def TAt (C : Matrix (Fin n) (Ix R S) ℂ) : Set (UA σ J) :=
  {k | k ∈ GAt σ J τ w ∧ ∃ d : Ix R S → ℂ, cmp (τ w) k * C = C * Matrix.diagonal d}
def IsAdapted (Y : Spc F E n) (C : Matrix (Fin n) (Ix R S) ℂ) : Prop :=
  IsFrame (herm Y.J (τ w)) C ∧ Y.θ w * C = C * Jm R S
def IsRightAct (C : Matrix (Fin n) (Ix R S) ℂ) (T : Submodule ℂ (UA σ J → ℂ)) (act : Mat R S →ₗ[ℂ] Module.End ℂ T) : Prop :=
  ∀ γ ∈ LinesAt σ J τ w, ∀ X, IsGenAt (τ w) C γ X → ∀ f : T, HasRDer γ (f : UA σ J → ℂ) (act X f : T)
structure IsGKAt (C : Matrix (Fin n) (Ix R S) ℂ) (T : Submodule ℂ (UA σ J → ℂ)) (act : Mat R S →ₗ[ℂ] Module.End ℂ T) :
    Prop where
  frame : IsFrame (herm J (τ w)) C
  der : IsRightAct τ w C T act
  lie : IsLieAct act
  kfin : ∀ v, ∃ W : Submodule ℂ T, FiniteDimensional ℂ W ∧ v ∈ W ∧ KStable act W
  wts : ∀ v, v ∈ ⨆ μ : Ix R S → ℚ, wtSub act μ
def Stable (Y : Spc F E n) (C : Matrix (Fin n) (Ix R S) ℂ) (T : Submodule ℂ (UA σ Y.J → ℂ)) : Prop :=
  IsAdapted τ w Y C ∧ (∀ h ∈ finK σ Y τ, ∀ f ∈ T, rT h f ∈ T) ∧ ∃ act, IsGKAt τ w C T act
def GenBy (C : Matrix (Fin n) (Ix R S) ℂ) (T : Submodule ℂ (UA σ J → ℂ)) (Λ : Ix R S → ℚ) : Prop :=
  ∃ act, IsGKAt τ w C T act ∧ genSub act (isoPart act Λ) = ⊤
variable (σ) in

def IsKFinAt (Y : Spc F E n) (f : UA σ Y.J → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ {φ | ∃ k ∈ KAt σ τ w Y, φ = rT k f})
def isoK (Y : Spc F E n) {T : Submodule ℂ (UA σ Y.J → ℂ)} (act : Mat R S →ₗ[ℂ] Module.End ℂ T) (Λ : Ix R S → ℚ) :
    Submodule ℂ (UA σ Y.J → ℂ) :=
  Submodule.span ℂ {φ | ∃ k ∈ KAt σ τ w Y, ∃ v ∈ hwSub act Λ, φ = rT k (v : UA σ Y.J → ℂ)}
variable {τ w} {C : Matrix (Fin n) (Ix R S) ℂ} {T : Submodule ℂ (UA σ J → ℂ)}
def IsGKAt.toGKMod {act : Mat R S →ₗ[ℂ] Module.End ℂ T} (h : IsGKAt τ w C T act) : GKMod R S where
  V := T
  act := act
  lie := h.lie
  kfin := h.kfin
  wts := h.wts
theorem genBy_iff_hw {Λ : Ix R S → ℚ} :
    GenBy τ w C T Λ ↔ ∃ act, IsGKAt τ w C T act ∧ genSub act (hwSub act Λ) = ⊤ := by
  simp only [GenBy, genSub_isoPart]
theorem HasRDer.unique {γ : Multiplicative ℝ →* UA σ J} {f f₁ f₂ : UA σ J → ℂ} (h₁ : HasRDer γ f f₁) (h₂ : HasRDer γ f f₂) :
    f₁ = f₂ := funext fun g => (h₁ g).unique (h₂ g)
open Classical in

def liftAt [IsTotallyReal F] (τ : ∀ w : InfinitePlace F, EmbOver E w) (w : InfinitePlace F) (ξ : E)
    (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) (AE F E) := 1 + liftM τ ξ (Pi.single w (G - 1))
open Classical in

theorem liftAt_map [IsTotallyReal F] {ξ : E} (hξ : ∀ w, ((τ w).1 ξ).im ≠ 0) (G : Matrix (Fin n) (Fin n) ℂ)
    (w' : InfinitePlace F) : (liftAt τ w ξ G).map (piInf (τ w')) = if w' = w then G else 1 := by
  rw [liftAt, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), OneParam.liftM_map τ hξ]
  split_ifs with e
  · subst e; rw [Pi.single_eq_same, add_sub_cancel]
  · rw [Pi.single_eq_of_ne e, add_zero]
theorem at_liftAt [IsTotallyReal F] (ξ : E) (G : Matrix (Fin n) (Fin n) ℂ) : At (evI F) (liftAt τ w ξ G - 1) := by
  rw [liftAt, add_sub_cancel_left]
  exact at_liftM τ ξ _
theorem map_cA_map (hCM : IsCMExt F E σ) (τ : EmbOver E w) (A : Matrix (Fin n) (Fin n) (AE F E)) :
    (A.map (cA σ)).map (piInf τ) = (A.map (piInf τ)).map star := by
  rw [Matrix.map_map, Matrix.map_map]
  congr 1
  funext z
  exact piInf_cA hCM τ z
theorem exists_lift (hCM : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (w : InfinitePlace F)
    (J : Matrix (Fin n) (Fin n) E) : ∃ L : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) (AE F E), Continuous L ∧ L 1 = 1 ∧
      (∀ G H, L (G * H) = L G * L H) ∧ (∀ G, At (evI F) (L G - 1)) ∧ (∀ G, (L G).map (piInf (τ w)) = G) ∧
      (∀ G w', w' ≠ w → (L G).map (piInf (τ w')) = 1) ∧
      ∀ G, Gᵀ * herm J (τ w) * G.map star = herm J (τ w) → (L G)ᵀ * incM F J * (L G).map (cA σ) = incM F J := by
  classical
  have := hCM.1
  obtain ⟨ξ, hξ⟩ := exists_moved hCM
  have hξ' : ∀ w, ((τ w).1 ξ).im ≠ 0 := fun w => im_ne_zero hCM hξ (τ w).1
  haveI : ContinuousAdd (AE F E) := IsModuleTopology.toContinuousAdd (AF F) (AE F E)
  refine ⟨liftAt τ w ξ, continuous_const.add ((continuous_liftM τ ξ).comp ((continuous_single w).comp
    (continuous_id.sub continuous_const))), ?_, fun G H => ?_, at_liftAt ξ, fun G => by rw [liftAt_map hξ', if_pos rfl],
    fun G w' e => by rw [liftAt_map hξ', if_neg e], fun G hG => ?_⟩
  · refine eq_of_at hCM τ (at_liftAt ξ 1) fun w' => ?_
    rw [liftAt_map hξ', ite_self, Matrix.map_one _ (map_zero _) (map_one _)]
  · refine (eq_of_at hCM τ ?_ fun w' => ?_).symm
    · have e : liftAt τ w ξ G * liftAt τ w ξ H - liftAt τ w ξ (G * H) =
          (liftAt τ w ξ G - 1) * liftAt τ w ξ H + (liftAt τ w ξ H - 1) - (liftAt τ w ξ (G * H) - 1) := by noncomm_ring
      rw [e]
      exact at_sub (at_add (at_mul_right (at_liftAt ξ G) _) (at_liftAt ξ H)) (at_liftAt ξ _)
    · rw [Matrix.map_mul, liftAt_map hξ', liftAt_map hξ', liftAt_map hξ']
      split_ifs <;> simp
  · set f := liftAt τ w ξ G with hf
    have hfat : At (evI F) (f - 1) := at_liftAt ξ G
    refine eq_of_at hCM τ ?_ fun w' => ?_
    · have e : fᵀ * incM F J * f.map (cA σ) - incM F J = (f - 1)ᵀ * incM F J * f.map (cA σ) + incM F J * (f - 1).map (cA σ) := by
        have e1 : (f - 1).map (cA σ) = f.map (cA σ) - 1 := by
          rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
        rw [e1, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one]
        abel
      rw [e]
      exact at_add (at_mul_right (at_mul_right (at_transpose hfat) _) _) (at_mul_left (at_map_cA σ hfat) _)
    · rw [Matrix.map_mul, Matrix.map_mul, map_cA_map hCM, Matrix.transpose_map, hf, liftAt_map hξ', incM_map]
      split_ifs with e
      · subst e
        rw [herm, Matrix.mul_smul, Matrix.smul_mul] at hG
        exact smul_right_injective _ Complex.I_ne_zero hG
      · rw [Matrix.transpose_one, Matrix.one_mul, Matrix.map_one _ (by simp) (by simp), Matrix.mul_one]
theorem exists_lineAt (hCM : IsCMExt F E σ) (hC : IsFrame (herm J (τ w)) C) {X : Mat R S} (hX : X ∈ upq R S) :
    ∃ γ ∈ LinesAt σ J τ w, IsGenAt (τ w) C γ X := by
  obtain ⟨L, hc, h1, hm, hat, hw, hw', hu⟩ := exists_lift hCM τ w J
  obtain ⟨hF, C', hC'⟩ := hC
  have hL : C' * C = 1 := frame_inv hF hC'
  set f : ℝ → Matrix (Fin n) (Fin n) (AE F E) := fun t => L (C * NormedSpace.exp (t • X) * C') with hf
  have hfadd : ∀ s t, f (s + t) = f s * f t := fun s t => by simp only [hf]; rw [conj_add hL, hm]
  have hf0 : f 0 = 1 := by simp only [hf]; rw [conj_zero hC', h1]
  have hfc : Continuous f := hc.comp ((continuous_const.matrix_mul (continuous_exp_smul X)).matrix_mul continuous_const)
  let g : ℝ → UA σ J := fun t => ⟨⟨f t, f (-t), by rw [← hfadd, add_neg_cancel, hf0],
    by rw [← hfadd, neg_add_cancel, hf0]⟩, hu _ (conj_unitary hF hC' hX t)⟩
  let γ : Multiplicative ℝ →* UA σ J :=
    { toFun := fun t => g (Multiplicative.toAdd t)
      map_one' := Subtype.ext (Units.ext hf0)
      map_mul' := fun x y => Subtype.ext (Units.ext (hfadd _ _)) }
  refine ⟨γ, ⟨?_, fun t => ⟨hat _, hw' _⟩⟩, fun t => ?_⟩
  · have hu : Continuous fun t : Multiplicative ℝ => ((g (Multiplicative.toAdd t)).1 : GL (Fin n) (AE F E)) :=
      Units.continuous_iff.2 ⟨hfc.comp continuous_toAdd, (hfc.comp continuous_neg).comp continuous_toAdd⟩
    exact hu.subtype_mk _
  · change (f t).map (piInf (τ w)) * C = _
    rw [hf, hw, Matrix.mul_assoc, hL, Matrix.mul_one]
theorem IsRightAct.unique (hCM : IsCMExt F E σ) (hC : IsFrame (herm J (τ w)) C) {a b : Mat R S →ₗ[ℂ] Module.End ℂ T}
    (ha : IsRightAct τ w C T a) (hb : IsRightAct τ w C T b) : a = b := by
  have key : ∀ X ∈ upq R S, a X = b X := fun X hX => by
    obtain ⟨γ, hγ, h⟩ := exists_lineAt hCM hC hX
    exact LinearMap.ext fun f => Subtype.ext ((ha γ hγ X h f).unique (hb γ hγ X h f))
  refine LinearMap.ext fun Z => ?_
  obtain ⟨X, hX, Y, hY, rfl⟩ := exists_upq_add Z
  rw [map_add, map_add, map_smul, map_smul, key X hX, key Y hY]
theorem exists_isGKAt_range (hCM : IsCMExt F E σ) (hC : IsFrame (herm J (τ w)) C) (M : GKMod R S)
    (φ : M.V →ₗ[ℂ] (UA σ J → ℂ))
    (hφ : ∀ γ ∈ LinesAt σ J τ w, ∀ X, IsGenAt (τ w) C γ X → ∀ v, HasRDer γ (φ v) (φ (M.act X v))) :
    ∃ act, IsGKAt τ w C (LinearMap.range φ) act ∧ ∀ X v, act X (φ.rangeRestrict v) = φ.rangeRestrict (M.act X v) := by
  have hker : ∀ Z v, φ v = 0 → φ (M.act Z v) = 0 := fun Z v hv => by
    have key : ∀ X ∈ upq R S, φ (M.act X v) = 0 := fun X hX => by
      obtain ⟨γ, hγ, h⟩ := exists_lineAt hCM hC hX
      refine (hφ γ hγ X h v).unique fun g => ?_
      rw [hv]; exact hasDerivAt_const _ _
    obtain ⟨X, hX, Y, hY, rfl⟩ := exists_upq_add Z
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, key X hX, key Y hY, smul_zero,
      add_zero]
  have hs := φ.surjective_rangeRestrict
  obtain ⟨s, hs'⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  let act : Mat R S →ₗ[ℂ] Module.End ℂ (LinearMap.range φ) :=
    { toFun := fun X => φ.rangeRestrict ∘ₗ M.act X ∘ₗ s
      map_add' := fun X Y => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun c X => by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul]; rfl }
  have heq : ∀ X v, act X (φ.rangeRestrict v) = φ.rangeRestrict (M.act X v) := fun X v => by
    have h0 : φ (s (φ.rangeRestrict v) - v) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val (LinearMap.congr_fun hs' (φ.rangeRestrict v))
    have h1 := hker X _ h0
    rw [map_sub, map_sub, sub_eq_zero] at h1
    exact Subtype.ext h1
  refine ⟨act, ⟨hC, fun γ hγ X hX f => ?_, fun X Y => LinearMap.ext fun f => ?_, fun f => ?_, fun f => ?_⟩, heq⟩
  all_goals obtain ⟨v, rfl⟩ := hs f
  · rw [heq]; exact hφ γ hγ X hX v
  · rw [heq, M.lie X Y]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, heq, map_sub]
  · obtain ⟨W, hW, hv, hK⟩ := M.kfin v
    refine ⟨W.map φ.rangeRestrict, inferInstance, Submodule.mem_map_of_mem hv, ?_⟩
    rintro X hX _ ⟨y, hy, rfl⟩
    rw [heq]; exact Submodule.mem_map_of_mem (hK X hX y hy)
  · have : (⨆ μ, wtSub M.act μ) ≤ (⨆ μ, wtSub act μ).comap φ.rangeRestrict :=
      iSup_le fun μ y hy => Submodule.mem_iSup_of_mem μ (map_mem_wtSub heq hy)
    exact this (M.wts v)
theorem genBy_range (hCM : IsCMExt F E σ) (hC : IsFrame (herm J (τ w)) C) (M : GKMod R S) (φ : M.V →ₗ[ℂ] (UA σ J → ℂ))
    (hφ : ∀ γ ∈ LinesAt σ J τ w, ∀ X, IsGenAt (τ w) C γ X → ∀ v, HasRDer γ (φ v) (φ (M.act X v))) {Λ : Ix R S → ℚ}
    (hΛ : genSub M.act (hwSub M.act Λ) = ⊤) : GenBy τ w C (LinearMap.range φ) Λ := by
  obtain ⟨act, h, e⟩ := exists_isGKAt_range hCM hC M φ hφ
  exact genBy_iff_hw.2 ⟨act, h, genSub_hw_of_surjective φ.surjective_rangeRestrict e hΛ⟩
def c₁ (a a' p q : ℕ) : ℚ := ((a : ℚ) + a' - 2 * (p + q)) / 2
def c₂ (a p : ℕ) : ℚ := ((a : ℚ) - 2 * p) / 2
def x₁ (a a' p q : ℕ) (κ : ℤ) : ℚ := (κ : ℚ) / 2 - c₁ a a' p q + c₂ a p
def x₂ (a p : ℕ) : ℚ := c₂ a p
def y₁ (a a' p q : ℕ) (κ : ℤ) : ℚ := (κ : ℚ) / 2 + c₁ a a' p q - c₂ a p
def y₂ (a p : ℕ) : ℚ := -c₂ a p
abbrev laC (R S a p i : ℕ) (κ : ℤ) : Ix R S → ℚ := lam (a - p - i) (p - i) R S κ
def laAt (B : Base F E) (w : InfinitePlace F) (R S a p i : ℕ) : Ix R S → ℚ :=
  fun c => laC R S a p i (B.mα w - B.mβ w) c + (B.mβ w : ℚ) / 2
section Entries
variable {a a' p q i j : ℕ} (κ : ℤ)
end Entries
example : (List.ofFn fun k : Fin 5 => laC 5 1 4 1 0 8 (.inl k)) = [3, 3, 3, 1, 1] ∧ laC 5 1 4 1 0 8 (.inr 0) = 5 := by
  simp [lam, cPair, List.ofFn_succ]; norm_num
def stdWt (c : Ix R S) : Ix R S → ℚ := fun d => if d = c then 1 else 0
theorem single_mem_wtSub (c : Ix R S) :
    Pi.single c (1 : ℂ) ∈ wtSub (Matrix.toLin' : Mat R S ≃ₗ[ℂ] _).toLinearMap (stdWt c) := mem_wtSub.2 fun d => by
  ext e
  by_cases h : d = c <;> simp [Eab, stdWt, h, Matrix.single_apply, Pi.single_apply, eq_comm]
variable (R S) in

abbrev stdMod : GKMod R S where
  V := Ix R S → ℂ
  act := (Matrix.toLin' : Mat R S ≃ₗ[ℂ] _).toLinearMap
  lie := fun X Y => by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]
  kfin := fun _ => ⟨⊤, inferInstance, trivial, fun _ _ _ _ => trivial⟩
  wts := fun v => by
    rw [pi_eq_sum_univ' v]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (single_mem_wtSub c))
theorem stdMod_gen : genSub (stdMod (R + 1) S).act (hwSub (stdMod (R + 1) S).act (stdWt (.inl 0))) = ⊤ := by
  have h0 : Pi.single (.inl 0) (1 : ℂ) ∈ hwSub (stdMod (R + 1) S).act (stdWt (.inl 0)) :=
    mem_hwSub.2 ⟨mem_wtSub.1 (single_mem_wtSub _), fun b c hbc => by
      have : c ≠ .inl 0 := by
        rintro rfl
        cases b <;> simp [posC] at hbc
      ext e
      simp [Eab, Matrix.single_apply, this]⟩
  refine eq_top_iff.2 fun v _ => ?_
  rw [pi_eq_sum_univ' v]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  have := act_mem_genSub _ _ (Eab c (.inl 0)) (subset_genSub (stdMod (R + 1) S).act _ h0)
  convert this using 1
  ext e
  simp [Eab, Matrix.single_apply, Pi.single_apply, eq_comm]
def coef (τ : EmbOver E w) (C : Matrix (Fin n) (Ix R S) ℂ) (i : Fin n) : (Ix R S → ℂ) →ₗ[ℂ] (UA σ J → ℂ) :=
  LinearMap.pi fun g => LinearMap.proj i ∘ₗ Matrix.toLin' (cmp τ g * C)
theorem coef_apply (τ : EmbOver E w) (i : Fin n) (v : Ix R S → ℂ) (g : UA σ J) :
    coef τ C i v g = ((cmp τ g * C) *ᵥ v) i := rfl
theorem hasRDer_coef (τ : EmbOver E w) (i : Fin n) {γ : Multiplicative ℝ →* UA σ J} {X : Mat R S} (hX : IsGenAt τ C γ X)
    (v : Ix R S → ℂ) : HasRDer γ (coef τ C i v) (coef τ C i (X *ᵥ v)) := fun g => by
  letI : NormedRing (Mat R S) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Mat R S) := Matrix.linftyOpNormedAlgebra
  let l : Mat R S →ₗ[ℝ] ℂ :=
    { toFun := fun A => ((cmp τ g * C) *ᵥ (A *ᵥ v)) i
      map_add' := fun A B => by simp [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun c A => by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }
  have h := (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const X (0 : ℝ))
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change ((cmp τ (g * _) * C) *ᵥ v) i = ((cmp τ g * C) *ᵥ (NormedSpace.exp (t • X) *ᵥ v)) i
  rw [cmp_mul, Matrix.mul_assoc, hX t, Matrix.mulVec_mulVec, Matrix.mul_assoc]
theorem stable_genBy_coef (hCM : IsCMExt F E σ) {Y : Spc F E n} {C : Matrix (Fin n) (Ix (R + 1) S) ℂ}
    (hC : IsAdapted τ w Y C) (i : Fin n) : Stable τ w Y C (LinearMap.range (coef (σ := σ) (τ w) C i)) ∧
      GenBy τ w C (LinearMap.range (coef (σ := σ) (J := Y.J) (τ w) C i)) (stdWt (.inl 0)) := by
  have h := genBy_range (J := Y.J) hCM hC.1 (stdMod _ _) (coef (τ w) C i) (fun γ _ X hX v => hasRDer_coef _ i hX v) stdMod_gen
  refine ⟨⟨hC, ?_, h.imp fun _ h => h.1⟩, h⟩
  rintro k - _ ⟨v, rfl⟩
  obtain ⟨C', hC'⟩ := hC.1.2
  refine ⟨(C' * cmp (τ w) k * C) *ᵥ v, funext fun g => ?_⟩
  rw [rT_apply, coef_apply, coef_apply, cmp_mul, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C C', hC', Matrix.one_mul]
variable (F E) in

def hypPlane : Spc F E 2 := ⟨!![0, 1; -1, 0], ⊤, fun _ => !![0, -2 * Complex.I; Complex.I / 2, 0], fun _ => 1⟩
def hypFrame : Matrix (Fin 2) (Ix 1 1) ℂ :=
  Matrix.of fun r => Sum.elim (fun _ => ![1, Complex.I / 2] r) fun _ => ![1, -Complex.I / 2] r
theorem isAdapted_hyp : IsAdapted τ w (hypPlane F E) hypFrame := by
  refine ⟨⟨?_, Matrix.of (Sum.elim (fun _ => ![1 / 2, -Complex.I]) fun _ => ![1 / 2, Complex.I]), ?_⟩, ?_⟩
  · ext (b | b) (c | c) <;> rw [Subsingleton.elim b 0, Subsingleton.elim c 0] <;>
      simp [herm, hypPlane, hypFrame, Jm, Formalism.UG.Jpq, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.ext_iff] <;> norm_num
  · ext r s
    fin_cases r <;> fin_cases s <;> simp [hypFrame, Matrix.mul_apply, Complex.ext_iff] <;> norm_num
  · ext r (c | c) <;> rw [Subsingleton.elim c 0] <;> fin_cases r <;>
      simp [hypPlane, hypFrame, Jm, Formalism.UG.Jpq, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
theorem exists_stable_hyp (hCM : IsCMExt F E σ) : ∃ T : Submodule ℂ (UA σ (hypPlane F E).J → ℂ),
    Stable τ w (hypPlane F E) hypFrame T ∧ GenBy τ w hypFrame T (stdWt (.inl 0)) ∧
      ∀ act, IsRightAct τ w hypFrame T act → act (Eab (.inr 0) (.inl 0)) ≠ 0 := by
  have h := stable_genBy_coef (R := 0) (τ := τ) (w := w) hCM isAdapted_hyp 0
  refine ⟨_, h.1, h.2, fun act ha h0 => ?_⟩
  obtain ⟨b, hb, e⟩ := exists_isGKAt_range (J := (hypPlane F E).J) hCM (isAdapted_hyp (τ := τ) (w := w)).1 (stdMod 1 1)
    (coef (τ w) hypFrame 0) fun γ _ X hX v => hasRDer_coef _ 0 hX v
  have e1 := e (Eab (.inr 0) (.inl 0)) (Pi.single (.inl 0) 1)
  rw [← IsRightAct.unique hCM hb.frame ha hb.der, h0] at e1
  have e2 : (0 : ℂ) = ((cmp (τ w) (1 : UA σ (hypPlane F E).J) * hypFrame) *ᵥ
      (Eab (.inr 0) (.inl 0) *ᵥ Pi.single (.inl 0) 1)) 0 := congrFun (congrArg Subtype.val e1) 1
  rw [cmp_one, Matrix.one_mul] at e2
  simp [Eab, hypFrame, Matrix.mulVec, dotProduct, Matrix.single_apply] at e2
example : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (σ : E →ₐ[F] E) (τ : ∀ w : InfinitePlace F, EmbOver E w) (w : InfinitePlace F)
    (T : Submodule ℂ (UA σ (hypPlane F E).J → ℂ)), IsCMExt F E σ ∧ Stable τ w (hypPlane F E) hypFrame T ∧
      GenBy τ w hypFrame T (stdWt (.inl 0)) ∧ ∀ act, IsRightAct τ w hypFrame T act → act (Eab (.inr 0) (.inl 0)) ≠ 0 := by
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
  haveI : IsCMField (CyclotomicField 3 ℚ) := IsCyclotomicExtension.Rat.isCMField _ (S := {3}) ⟨3, rfl, by norm_num⟩
  have hCM : IsCMExt (maximalRealSubfield (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)
      (IsCMField.complexConj (CyclotomicField 3 ℚ)).toAlgHom :=
    ⟨inferInstance, inferInstance, Algebra.IsQuadraticExtension.finrank_eq_two _ _,
      fun τ x => IsCMField.complexEmbedding_complexConj _ τ x⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace (maximalRealSubfield (CyclotomicField 3 ℚ))) := inferInstance
  obtain ⟨T, hT⟩ := exists_stable_hyp (τ := fun _ => Classical.arbitrary _) (w := w) hCM
  exact ⟨_, _, _, _, _, _, _, _, _, w, T, hCM, hT⟩
end GlobalTheory.ThK.RealK
end


