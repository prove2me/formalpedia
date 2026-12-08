-- Prove2me | solution 1 for GlobalTheory.ConstStageFlag.constTerm_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:58:00.189181+00:00
-- url     : https://prove2.me/submissions/34116004-721a-441f-874c-fe4d406201a2

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_5d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMonoStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneUnipotentDecompositionStatement
import Definitions.hex_18.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneLeviDecompositionStatement
import Definitions.hex_20.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureSemidirectClosedSubgroupStatement
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementSecond
import Theorems.hex_bd.hex_b5.Thm_GlobalTheory_ConstStageFlag_conj_mem_unip_of_isLevi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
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
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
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
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_43.hex_6b.Thm_GlobalTheory_CtTyp_coe_twAbs
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_70.hex_5d.Thm_GlobalTheory_Cusp_IsoFlag_mem_unip_iff
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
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
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_39.hex_64.Thm_GlobalTheory_SemiHaar_countable_subgroupOf
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_38.hex_fc.Thm_GlobalTheory_StdPar_isClosed_unip
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_3c.hex_e2.Thm_GlobalTheory_T_cocompact_standardParabolicUnipotentRadical_wittFrame
import Theorems.hex_fb.hex_24.Thm_GlobalTheory_T_quotient_measure_semidirect_closed_subgroup
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_T_skew_plane_levi_decomposition
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_T_skew_plane_unipotent_decomposition
import Theorems.hex_34.hex_6b.Thm_GlobalTheory_T_standardParabolicUnipotent_mono
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_exists_leviHom
import Theorems.hex_2f.hex_24.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_levi_unique
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_mem_unip_iff
import Theorems.hex_48.hex_8a.Thm_GlobalTheory_ThK_GLTwo_continuous_toGAd
import Theorems.hex_e4.hex_57.Thm_GlobalTheory_ThK_GLTwo_toGAd_mem_ratPts
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_12.hex_99.Thm_GlobalTheory_UnipCT_isClosed_unip
import Theorems.hex_30.hex_16.Thm_GlobalTheory_UnipCT_topFacts
import Theorems.hex_58.hex_b3.Thm_GlobalTheory_UnipCocptForm_mem_unip_iff
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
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
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CtTyp.coe_twAbs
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
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ConstStageFlag
open GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.GLTwo
namespace GlobalTheory.ConstStageFlag
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (hσ : ∀ x, σ (σ x) = x) (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁), (∀ i j, σ (W.J j i) = -W.J i j) → n = n₁ + 2 →
      form σ W.J H.x H.x = 0 → form σ W.J H.y H.y = 0 → form σ W.J H.x H.y = 1 →
      (∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0) → H.ιᵀ * W.J * H.ι.map σ = W₁.J →
      ∀ (c₀ : E) (hc₀ : c₀ ≠ 0), IsHermND σ (c₀ • W₁.J.map σ) → IsHermND σ (c₀ • W.J.map σ) →
      (∃ (μ : Measure (unip σ W H)) (𝓕 : Set (unip σ W H)), μ.IsHaarMeasure ∧
        IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H)) 𝓕 μ ∧ μ 𝓕 = 1) →
      ∀ M : UA σ W₁.J → UA σ W.J, Continuous M → (∀ h₁, IsLevi (W₁ := W₁) H 1 h₁ (M h₁)) →
      (∀ γ ∈ ratU σ W₁.J, M γ ∈ ratU σ W.J) →
      ∀ (r : ℕ) (Xf Yf : Matrix (Fin n₁) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ (c₀ • W₁.J.map σ) Xf Yf →
      ∀ X' Y' : Matrix (Fin n) (Fin (r + 1)) E, GlobalTheory.SiegelSet.IsWittFrame σ (c₀ • W.J.map σ) X' Y' →
      (∀ k, X' k 0 = H.x k) → (∀ k, Y' k 0 = c₀⁻¹ * H.y k) →
      (∀ (k : Fin n) (i : Fin r), X' k i.succ = (H.ι * Xf) k i ∧ Y' k i.succ = (H.ι * Yf) k i) → ∀ S' : Finset (Fin r),
      ∀ (f fa : UA σ W.J → ℂ), Continuous f → (∀ γ ∈ ratU σ W.J, ∀ x, f (γ * x) = f x) → IsCT H f fa →
      ∀ c'' : GAd σ (c₀ • W.J.map σ) → ℂ,
      GlobalTheory.StdPar.IsConstAlong σ (c₀ • W.J.map σ) X' (insert 0 (S'.map (Fin.succEmb r))) (fun x => f ((GlobalTheory.ThK.SquareIntegrability.toGAd hσ W.J hc₀).symm x)) c'' →
      ∀ (μ₁ : Measure (GlobalTheory.StdPar.unip σ (c₀ • W₁.J.map σ) Xf S')) (𝓕₁ : Set (GlobalTheory.StdPar.unip σ (c₀ • W₁.J.map σ) Xf S')),
        μ₁.IsHaarMeasure → IsFundamentalDomain ((ratPts σ (c₀ • W₁.J.map σ)).subgroupOf (GlobalTheory.StdPar.unip σ (c₀ • W₁.J.map σ) Xf S')) 𝓕₁ μ₁ →
        μ₁ 𝓕₁ = 1 → ∀ G : UA σ W.J,
        c'' (GlobalTheory.ThK.SquareIntegrability.toGAd hσ W.J hc₀ G) = ∫ u in 𝓕₁, fa (M ((GlobalTheory.ThK.SquareIntegrability.toGAd hσ W₁.J hc₀).symm (u : GAd σ (c₀ • W₁.J.map σ))) * G) ∂μ₁ := by
  intro F E _ _ _ _ _ σ hcm hσ n n₁ W W₁ H hsk hn hxx hyy hxy horth hgram c₀ hc₀ hN₁ hN hdom M hMc hML hMr r Xf Yf hWf
    X' Y' hW' hX0 hY0 hXs S' f fa hfc hfinv hct c'' hc'' μ₁ 𝓕₁ hμ₁ h𝓕₁ h𝓕₁1 G
  have hd₁ : W₁.J.det ≠ 0 := fun h0 => hN₁.2 (by
    have e' : (W₁.J.map σ).det = (σ : E →+* E) W₁.J.det := by rw [RingHom.map_det]; rfl
    rw [Matrix.det_smul, e', h0, map_zero, mul_zero])
  have hHP : IsHypPlane σ H W W₁ := ⟨hn, hxx, hyy, hxy, horth, hgram⟩
  obtain ⟨M', hM'c, hM'L, -⟩ := hHP.exists_leviHom hσ hsk hd₁
  have hMM : ∀ h, M h = M' h := fun h => hHP.levi_unique hσ hsk hd₁ (hML h) (hM'L h)
  let N := GlobalTheory.StdPar.unip σ (c₀ • W.J.map σ) X' {0}
  let R := GlobalTheory.StdPar.unip σ (c₀ • W.J.map σ) X' (insert 0 (S'.map (Fin.succEmb r)))
  let H₁ := GlobalTheory.StdPar.unip σ (c₀ • W₁.J.map σ) Xf S'
  let s : H₁ →* GAd σ (c₀ • W.J.map σ) :=
    (toGAd hσ W.J hc₀).toMonoidHom.comp (M'.comp ((toGAd hσ W₁.J hc₀).symm.toMonoidHom.comp H₁.subtype))
  have hs : ∀ h : H₁, s h = toGAd hσ W.J hc₀ (M ((toGAd hσ W₁.J hc₀).symm h)) := fun h => by
    show toGAd hσ W.J hc₀ (M' ((toGAd hσ W₁.J hc₀).symm h.1)) = _
    rw [hMM]
  have he := (continuous_toGAd hσ W.J hc₀).1
  have hes := (continuous_toGAd hσ W.J hc₀).2
  have hes₁ := (continuous_toGAd hσ W₁.J hc₀).2
  have hsc : Continuous s := he.comp (hM'c.comp (hes₁.comp continuous_subtype_val))
  have hmemN : ∀ g : UA σ W.J, g ∈ unip σ W H ↔ toGAd hσ W.J hc₀ g ∈ N := fun g =>
    hHP.mem_unip_iff hσ hsk hd₁ hc₀ hW' (Nat.succ_pos r) hX0 g
  have hNc : IsClosed (N : Set (GAd σ (c₀ • W.J.map σ))) := GlobalTheory.StdPar.isClosed_unip {0} hcm hN hW'
  have hNR : N ≤ R := GlobalTheory.T.standardParabolicUnipotent_mono F E σ hcm n _ hN (r + 1) X' Y' hW' _ {0}
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  have hdec := GlobalTheory.T.skew_plane_unipotent_decomposition F E σ hcm hσ n n₁ W W₁ H hsk hn hxx hyy hxy horth hgram c₀ hc₀ hN₁ hN M hMc hML hMr r Xf Yf hWf
    X' Y' hW' hX0 hY0 hXs S'
  have hR : N ⊔ s.range = R := by
    apply le_antisymm
    · refine sup_le hNR ?_
      rintro _ ⟨h, rfl⟩
      rw [hs]
      exact (hdec _).2 ⟨1, one_mem _, h.1, h.2, by rw [map_one, one_mul]⟩
    · intro g hg
      obtain ⟨v, hv, u, hu, rfl⟩ := (hdec g).1 hg
      refine mul_mem (Subgroup.mem_sup_left ((hmemN v).1 hv)) (Subgroup.mem_sup_right ⟨⟨u, hu⟩, ?_⟩)
      rw [hs]
  have hnorm : ∀ x ∈ N, ∀ h, s h * x * (s h)⁻¹ ∈ N := by
    intro x hx h
    have hv : (toGAd hσ W.J hc₀).symm x ∈ unip σ W H := (hmemN _).2 (by rw [MulEquiv.apply_symm_apply]; exact hx)
    have := (hmemN _).1 (conj_mem_unip_of_isLevi W W₁ H _ _ (hML ((toGAd hσ W₁.J hc₀).symm h)) _ hv)
    rw [hs]
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using this
  obtain ⟨p, hpc, hpu, hpr⟩ := GlobalTheory.T.skew_plane_levi_decomposition F E σ hcm hσ n n₁ W W₁ H hsk hn hxx hyy hxy horth hgram c₀ hc₀ hN₁ hN M hMc hML hMr r Xf Yf hWf
    X' Y' hW' hX0 hY0 hXs S'
  have hpp : ∀ (h : H₁) (x : N) (hm : x.1 * s h ∈ R), p ⟨x.1 * s h, hm⟩ = h := fun h x hm =>
    Subtype.ext (hpu _ ((toGAd hσ W.J hc₀).symm x.1) ((hmemN _).2 (by rw [MulEquiv.apply_symm_apply]; exact x.2)) h.1 h.2
      (by show x.1 * s h = _; rw [MulEquiv.apply_symm_apply, hs]))
  have hsrat : ∀ h : H₁, h.1 ∈ ratPts σ (c₀ • W₁.J.map σ) → s h ∈ ratPts σ (c₀ • W.J.map σ) := fun h hh => by
    rw [hs, toGAd_mem_ratPts]
    apply hMr
    rw [← toGAd_mem_ratPts hσ W₁.J hc₀, MulEquiv.apply_symm_apply]
    exact hh
  have hrat : ∀ x ∈ N, ∀ h : H₁, x * s h ∈ ratPts σ (c₀ • W.J.map σ) ↔
      x ∈ ratPts σ (c₀ • W.J.map σ) ∧ h ∈ (ratPts σ (c₀ • W₁.J.map σ)).subgroupOf H₁ := by
    intro x hx h
    rw [Subgroup.mem_subgroupOf]
    have hm : x * s h ∈ R := by
      rw [← hR]; exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right ⟨h, rfl⟩)
    constructor
    · intro hr
      have hh : h.1 ∈ ratPts σ (c₀ • W₁.J.map σ) := by
        have := hpr ⟨x * s h, hm⟩ hr
        rwa [hpp h ⟨x, hx⟩ hm] at this
      refine ⟨?_, hh⟩
      have := mul_mem hr (inv_mem (hsrat h hh))
      rwa [mul_inv_cancel_right] at this
    · rintro ⟨hx', hh⟩
      exact mul_mem hx' (hsrat h hh)
  haveI : Countable (ratPts σ (c₀ • W.J.map σ)) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma σ _
  haveI : Countable (ratPts σ (c₀ • W₁.J.map σ)) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma σ _
  haveI : Countable ((ratPts σ (c₀ • W₁.J.map σ)).subgroupOf H₁) := GlobalTheory.SemiHaar.countable_subgroupOf _ _
  haveI : LocallyCompactSpace H₁ := (GlobalTheory.StdPar.isClosed_unip S' hcm hN₁ hWf).locallyCompactSpace
  obtain ⟨K, hK, hcov⟩ := GlobalTheory.T.cocompact_standardParabolicUnipotentRadical_wittFrame F E σ hcm n₁ _ hN₁ r Xf Yf hWf S'

  obtain ⟨μH, 𝓕H, hμH, h𝓕H, h𝓕H1⟩ := hdom
  let e' : unip σ W H ≃* N :=
    { toFun := fun u => ⟨toGAd hσ W.J hc₀ u.1, (hmemN u.1).1 u.2⟩
      invFun := fun v => ⟨(toGAd hσ W.J hc₀).symm v.1, (hmemN _).2 (by rw [MulEquiv.apply_symm_apply]; exact v.2)⟩
      left_inv := fun u => Subtype.ext ((toGAd hσ W.J hc₀).symm_apply_apply u.1)
      right_inv := fun v => Subtype.ext ((toGAd hσ W.J hc₀).apply_symm_apply v.1)
      map_mul' := fun u v => Subtype.ext (map_mul (toGAd hσ W.J hc₀) u.1 v.1) }
  have he' : Continuous e' := (he.comp continuous_subtype_val).subtype_mk _
  have hes' : Continuous e'.symm := (hes.comp continuous_subtype_val).subtype_mk _
  haveI : BorelSpace (UA σ W.J) := ⟨rfl⟩
  haveI := (GlobalTheory.UnipCT.topFacts (F := F) σ W.J).1
  let t : unip σ W H ≃ₜ N := ⟨e'.toEquiv, he', hes'⟩
  let me := t.toMeasurableEquiv
  let ν : Measure N := μH.map me
  have hmp : MeasurePreserving me μH ν := ⟨me.measurable, rfl⟩
  have hmps : MeasurePreserving me.symm ν μH := hmp.symm
  haveI hν : ν.IsHaarMeasure := MulEquiv.isHaarMeasure_map μH e' he' hes'
  have hmemP : ∀ δ : (ratU σ W.J).subgroupOf (unip σ W H), e' δ.1 ∈ (ratPts σ (c₀ • W.J.map σ)).subgroupOf N := fun δ =>
    Subgroup.mem_subgroupOf.2 ((toGAd_mem_ratPts hσ W.J hc₀ δ.1.1).2 (Subgroup.mem_subgroupOf.1 δ.2))
  have hmemU : ∀ γ : (ratPts σ (c₀ • W.J.map σ)).subgroupOf N, e'.symm γ.1 ∈ (ratU σ W.J).subgroupOf (unip σ W H) :=
    fun γ => by
      refine Subgroup.mem_subgroupOf.2 ((toGAd_mem_ratPts hσ W.J hc₀ _).1 ?_)
      show toGAd hσ W.J hc₀ ((toGAd hσ W.J hc₀).symm γ.1.1) ∈ _
      rw [MulEquiv.apply_symm_apply]
      exact Subgroup.mem_subgroupOf.1 γ.2
  let fm : (ratU σ W.J).subgroupOf (unip σ W H) → (ratPts σ (c₀ • W.J.map σ)).subgroupOf N :=
    fun δ => ⟨e' δ.1, hmemP δ⟩
  have hfb : Function.Bijective fm :=
    ⟨fun a b hab => Subtype.ext (e'.injective (congrArg Subtype.val hab)),
      fun γ => ⟨⟨e'.symm γ.1, hmemU γ⟩, Subtype.ext (e'.apply_symm_apply γ.1)⟩⟩
  have hfd : IsFundamentalDomain ((ratPts σ (c₀ • W.J.map σ)).subgroupOf N) (me.symm ⁻¹' 𝓕H) ν :=
    h𝓕H.preimage_of_equiv hmps.quasiMeasurePreserving hfb fun δ x => by
      show e'.symm (e' δ.1 * x) = δ.1 * e'.symm x
      rw [map_mul, e'.symm_apply_apply]
  have hmass : ν (me.symm ⁻¹' 𝓕H) = 1 := by
    rw [show ν = μH.map me from rfl, me.map_apply, show me ⁻¹' (me.symm ⁻¹' 𝓕H) = 𝓕H from by ext; simp, h𝓕H1]
  haveI := hμ₁
  obtain ⟨κ, 𝓡, hκ, h𝓡, h𝓡1, hint⟩ := GlobalTheory.T.quotient_measure_semidirect_closed_subgroup (GAd σ (c₀ • W.J.map σ)) H₁ N R s hNc hsc hnorm hR ⟨p, hpc, hpp⟩
    (ratPts σ (c₀ • W.J.map σ)) ((ratPts σ (c₀ • W₁.J.map σ)).subgroupOf H₁) hrat K hK hcov μ₁ 𝓕₁ h𝓕₁ h𝓕₁1
    ν (me.symm ⁻¹' 𝓕H) hfd hmass
  let φ : GAd σ (c₀ • W.J.map σ) → ℂ := fun x => f ((toGAd hσ W.J hc₀).symm (x * toGAd hσ W.J hc₀ G))
  have hφc : Continuous φ := hfc.comp (hes.comp (continuous_id.mul continuous_const))
  have hφb : ∃ C, ∀ x ∈ R, ‖φ x‖ ≤ C := by
    obtain ⟨K'', hK'', hcov''⟩ := GlobalTheory.T.cocompact_standardParabolicUnipotentRadical_wittFrame F E σ hcm n _ hN (r + 1) X' Y' hW' (insert 0 (S'.map (Fin.succEmb r)))
    obtain ⟨C, hC⟩ := hK''.exists_bound_of_continuousOn ((hφc.comp continuous_subtype_val).continuousOn)
    refine ⟨C, fun x hx => ?_⟩
    obtain ⟨γ, hγ, hγK⟩ := hcov'' ⟨x, hx⟩
    have hγr : (toGAd hσ W.J hc₀).symm γ.1 ∈ ratU σ W.J := by
      rw [← toGAd_mem_ratPts hσ W.J hc₀, MulEquiv.apply_symm_apply]; exact Subgroup.mem_subgroupOf.1 hγ
    have h2 := hC _ hγK
    have h3 : φ ((γ * ⟨x, hx⟩ : R) : GAd σ (c₀ • W.J.map σ)) = φ x := by
      simp only [φ, Subgroup.coe_mul, mul_assoc, map_mul, hfinv _ hγr]
    rw [← h3]; exact h2
  refine (hc'' κ 𝓡 hκ h𝓡 h𝓡1 (toGAd hσ W.J hc₀ G)).trans ((hint φ hφc hφb).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  calc ∫ m in me.symm ⁻¹' 𝓕H, φ (m.1 * s h) ∂ν
      = ∫ m in me.symm ⁻¹' 𝓕H, (fun y => φ ((me y).1 * s h)) (me.symm m) ∂ν := by simp
    _ = ∫ y in 𝓕H, φ ((me y).1 * s h) ∂μH := hmps.setIntegral_preimage_emb me.symm.measurableEmbedding (fun y => φ ((me y).1 * s h)) 𝓕H
    _ = ∫ y in 𝓕H, f (y.1 * (M ((toGAd hσ W₁.J hc₀).symm h) * G)) ∂μH := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show f ((toGAd hσ W.J hc₀).symm (toGAd hσ W.J hc₀ y.1 * s h * toGAd hσ W.J hc₀ G)) = _
        rw [hs, ← map_mul, ← map_mul, MulEquiv.symm_apply_apply, mul_assoc]
    _ = fa (M ((toGAd hσ W₁.J hc₀).symm h) * G) := (hct μH 𝓕H hμH h𝓕H h𝓕H1 _).symm
end GlobalTheory.ConstStageFlag
