-- Prove2me | solution 1 for GlobalTheory.T.induced_line_kernel_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:02.41213+00:00
-- url     : https://prove2.me/submissions/27c03b9e-7ed8-42bf-8f9e-ff1fcee472ab

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
import Definitions.hex_46.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLineKernelDecomposition
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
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
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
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
import Theorems.hex_65.hex_ba.Thm_GlobalTheory_CentralExponent_exists_nabs_lt_one
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_43.hex_6b.Thm_GlobalTheory_CtTyp_coe_twAbs
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_22.hex_a7.Thm_GlobalTheory_JacLineSplit_Eigen_cellScalar_mul
import Theorems.hex_09.hex_6b.Thm_GlobalTheory_JacLineSplit_Eigen_cellScalar_positionOne_pair
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_JacLineSplit_Eigen_cellScalar_positionThree_pair
import Theorems.hex_0c.hex_63.Thm_GlobalTheory_JacLineSplit_Eigen_chain_split_simultaneous_eigen
import Theorems.hex_4e.hex_9d.Thm_GlobalTheory_JacLineSplit_Eigen_comm_of_scalar
import Theorems.hex_8e.hex_e9.Thm_GlobalTheory_JacLineSplit_Eigen_firstBlockScalar_comm
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_17.hex_15.Thm_GlobalTheory_LeviBlockExponentLocal_cellFunctor_ofChar_central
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
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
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
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_8b.hex_b9.Thm_GlobalTheory_SmGL_jac_mk
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_6d.hex_e5.Thm_GlobalTheory_UnitaryTransvection_step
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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


section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
namespace GlobalTheory.JacLineSplit.Eigen
open GlobalTheory.LeviBlockExponentLocal GlobalTheory.SplitWeil
section Lemmas
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem deltaHalf_positionOne {N : ℕ} (h : 2 ≤ N) (x : kˣ) :
    (deltaHalf k (fun j : Fin 3 => Fin (tripSizes 1 (N - 2) N j)) (firstBlockScalar k N x) : ℂ) =
      (absPow k (((N : ℂ) - 1) / 2) x : ℂ) := by
  rw [deltaHalf_apply, Fin.prod_univ_three, firstBlockScalar_apply, firstBlockScalar_apply, firstBlockScalar_apply]
  simp only [if_true, show ((1 : Fin 3) = 0) = False from by decide, show ((2 : Fin 3) = 0) = False from by decide,
    if_false, map_one, mul_one]
  have hd : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin (tripSizes 1 (N - 2) N 0)) x) = x := by
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    show Matrix.det (Matrix.scalar (Fin 1) (x : k)) = x
    rw [Matrix.det_fin_one]
    simp
  rw [hd]
  have e1 : ∀ n : ℕ, ∀ inst : Fintype (Fin n), @Fintype.card (Fin n) inst = n := fun n inst => by
    convert Fintype.card_fin n
  have hm : modExp (fun j : Fin 3 => Fin (tripSizes 1 (N - 2) N j)) 0 = (N : ℤ) - 1 := by
    unfold modExp
    simp only [Fin.sum_univ_three, Finset.sum_filter, Fintype.card_fin]
    simp [tripSizes]
    omega
  rw [hm]
  push_cast
  rfl
end Lemmas
section Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem col_outer (a a' : ℕ) (h : 2 ≤ a + a')
    (b : SizeMatrix (fun j : Fin 2 => Fin (![a, a'] j)) (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j)))
    (j : Fin 3) (hj : j ≠ 1) : b.1 0 j + b.1 1 j = 1 := by
  have := b.2.2 j
  simp only [Fin.sum_univ_two, Fintype.card_fin] at this
  rw [this]
  fin_cases j
  · simp [tripSizes]
  · exact absurd rfl hj
  · simp [tripSizes]; omega
private theorem rowOf_spec (a a' : ℕ) (h : 2 ≤ a + a')
    (b : SizeMatrix (fun j : Fin 2 => Fin (![a, a'] j)) (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j)))
    (j : Fin 3) (hj : j ≠ 1) (i : Fin 2) : b.1 i j = if i = rowOf a a' b j then 1 else 0 := by
  have hc := col_outer a a' h b j hj
  unfold rowOf
  by_cases h0 : b.1 0 j = 1
  · rw [if_pos h0]
    fin_cases i
    · simpa using h0
    · simp; omega
  · rw [if_neg h0]
    fin_cases i
    · simp; omega
    · simp; omega
private theorem sizeMatrix_eq (a a' : ℕ) (h : 2 ≤ a + a')
    (b b' : SizeMatrix (fun j : Fin 2 => Fin (![a, a'] j)) (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j)))
    (h0 : rowOf a a' b 0 = rowOf a a' b' 0) (h2 : rowOf a a' b 2 = rowOf a a' b' 2) : b = b' := by
  have e0 : ∀ i, b.1 i 0 = b'.1 i 0 := fun i => by
    rw [rowOf_spec a a' h b 0 (by decide) i, rowOf_spec a a' h b' 0 (by decide) i, h0]
  have e2 : ∀ i, b.1 i 2 = b'.1 i 2 := fun i => by
    rw [rowOf_spec a a' h b 2 (by decide) i, rowOf_spec a a' h b' 2 (by decide) i, h2]
  apply Subtype.ext
  funext i j
  have r := b.2.1 i
  have r' := b'.2.1 i
  rw [Fin.sum_univ_three] at r r'
  fin_cases j
  · exact e0 i
  · have := e0 i; have := e2 i; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *; omega
  · exact e2 i
end Main
private theorem rows_eq_of_exp (a a' : ℕ) (haa : a' < a) (x y x' y' : Fin 2)
    (he : (1 - ((![a, a'] x : ℕ) : ℝ)) + (((![a, a'] y : ℕ) : ℝ) - 1) / 2 =
      (1 - ((![a, a'] x' : ℕ) : ℝ)) + (((![a, a'] y' : ℕ) : ℝ) - 1) / 2) : x = x' ∧ y = y' := by
  have : (a' : ℝ) < a := by exact_mod_cast haa
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;> simp at he ⊢ <;> linarith
private theorem norm_absPow {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (s : ℂ) (x : kˣ) : ‖(absPow k s x : ℂ)‖ = nabs k x ^ s.re := by
  rw [val_absPow, Complex.norm_cpow_eq_rpow_re_of_pos (nabs_pos' k x)]
private theorem step_scalar {G V U : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ G V} (A B : Subrepresentation ρ) (σ : Representation ℂ G U)
    (φ : (subQuot A B).Equiv σ) (x : G) (c : ℂ) (hc : ∀ w, σ x w = c • w) :
    ∀ v ∈ A.toSubmodule, ρ x v - c • v ∈ B.toSubmodule := by
  intro v hv
  let xq : A.toSubmodule ⧸ Submodule.comap A.toSubmodule.subtype B.toSubmodule := Submodule.Quotient.mk ⟨v, hv⟩
  have hq : subQuot A B x xq = c • xq := by
    apply φ.toLinearEquiv.injective
    have h1 : φ.toLinearEquiv (subQuot A B x xq) = σ x (φ.toLinearEquiv xq) :=
      Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap x xq
    refine h1.trans ((hc _).trans ?_)
    exact (φ.toLinearEquiv.map_smul _ _).symm
  have h2 := (Submodule.Quotient.eq _).1 (show
    (Submodule.Quotient.mk (A.toRepresentation x ⟨v, hv⟩) :
      A.toSubmodule ⧸ Submodule.comap A.toSubmodule.subtype B.toSubmodule) =
      Submodule.Quotient.mk (c • (⟨v, hv⟩ : A.toSubmodule)) from hq)
  exact h2
section Geo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem geo_chain (hG : JacquetOfInducedFiltration k)
    {α β n : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype n] [DecidableEq n]
    {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
    (e : (Σ i, m i) ≃ n) (e' : (Σ j, m' j) ≃ n) (χ' : Levi k m →* ℂˣ) (hχ : IsSmoothChar χ') :
    ∃ (M : ℕ) (bb : Fin M ≃ SizeMatrix m m') (fr : ∀ t, ∀ i, (Σ j, Fin ((bb t).1 i j)) ≃ m i)
      (gc : ∀ t, ∀ j, (Σ i, Fin ((bb t).1 i j)) ≃ m' j)
      (S : Fin (M + 1) → Submodule ℂ (Jacquet (parInd e (ofChar χ')) (unipRad k e'))),
      S 0 = ⊥ ∧ S (Fin.last M) = ⊤ ∧ ∀ (x : Levi k m') (s : β → kˣ)
        (hx : ∀ j, x j = Matrix.GeneralLinearGroup.scalar _ (s j)) (t : Fin M),
        ∀ v ∈ S t.succ, jac e' (parInd e (ofChar χ')) x v -
          ((cellScalar (fr t) (gc t) χ' ⟨x, mem_relParab_of_scalar (gc t) x s hx⟩ : ℂˣ) : ℂ) • v ∈ S t.castSucc := by
  obtain ⟨M, bb, hbb⟩ := hG α β n m m' e e'
  obtain ⟨S, -, h0, htop, hS⟩ := hbb ℂ (ofChar χ') ((isSmooth_ofChar_iff _).2 hχ)
  refine ⟨M, bb, fun t => (bb t).nonempty_rows.some, fun t => (bb t).nonempty_cols.some,
    fun t => (S t).toSubmodule, by simp only [h0]; rfl, by simp only [htop]; rfl, fun x s hx t => ?_⟩
  exact step_scalar _ _ _ (Classical.choice (hS t _ _)) x _
    (cellFunctor_ofChar_central _ _ _ _ (mem_relParab_of_scalar _ x s hx) (comm_of_scalar x s hx))
private theorem group_rows {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} (h : 2 ≤ N)
    (π : Representation ℂ (GL (Fin N) k) V) {M : ℕ} (row : Fin M → Fin 2) (c : Fin 2 → kˣ → ℂ) (f : V)
    (w : Fin M → Jacquet π (unipRad k (linePlace h))) (hw : Submodule.Quotient.mk f = ∑ t, w t)
    (hwe : ∀ t y, jac (linePlace h) π (firstBlockScalar k N y) (w t) = c (row t) y • w t) :
    ∃ fa fb : V, f - fa - fb ∈ twKer π (unipRad k (linePlace h)) 1 ∧
      (∀ x : kˣ, π (leviEmb k (linePlace h) (firstBlockScalar k N x)) fa -
        ((absPow k (((N : ℂ) - 1) / 2) x : ℂ) * c 0 x) • fa ∈ twKer π (unipRad k (linePlace h)) 1) ∧
      (∀ x : kˣ, π (leviEmb k (linePlace h) (firstBlockScalar k N x)) fb -
        ((absPow k (((N : ℂ) - 1) / 2) x : ℂ) * c 1 x) • fb ∈ twKer π (unipRad k (linePlace h)) 1) := by
  have key : ∀ (i : Fin 2) (g : V),
      Submodule.Quotient.mk g = ∑ t ∈ Finset.univ.filter (fun t => row t = i), w t →
      ∀ x : kˣ, π (leviEmb k (linePlace h) (firstBlockScalar k N x)) g -
        ((absPow k (((N : ℂ) - 1) / 2) x : ℂ) * c i x) • g ∈ twKer π (unipRad k (linePlace h)) 1 := by
    intro i g hg x
    have h1 : jac (linePlace h) π (firstBlockScalar k N x) (Submodule.Quotient.mk g) = c i x • Submodule.Quotient.mk g := by
      rw [hg, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hwe, (Finset.mem_filter.1 ht).2]
    rw [jac_mk, Units.val_inv_eq_inv_val, deltaHalf_positionOne h, inv_smul_eq_iff₀ (Units.ne_zero _), smul_smul] at h1
    apply (Submodule.Quotient.eq _).1
    exact h1
  obtain ⟨fa, hfa⟩ := Submodule.Quotient.mk_surjective _ (∑ t ∈ Finset.univ.filter (fun t => row t = 0), w t)
  obtain ⟨fb, hfb⟩ := Submodule.Quotient.mk_surjective _ (∑ t ∈ Finset.univ.filter (fun t => row t = 1), w t)
  refine ⟨fa, fb, ?_, key 0 fa hfa, key 1 fb hfb⟩
  rw [sub_sub]
  apply (Submodule.Quotient.eq _).1
  refine hw.trans ?_
  rw [Submodule.Quotient.mk_add, hfa, hfb,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => row t = 0)]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize row t = r
  fin_cases r <;> simp
private theorem split_of_chain {V : Type} [AddCommGroup V] [Module ℂ V] (a a' : ℕ) (haa : a' < a) (h : 2 ≤ a + a')
    (χ : Fin 2 → kˣ →* ℂˣ) (hun : ∀ j, IsUnitaryChar (χ j))
    (π : Representation ℂ (GL (Fin (a + a')) k) V) (M : ℕ)
    (bb : Fin M ≃ SizeMatrix (fun j : Fin 2 => Fin (![a, a'] j))
      (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j)))
    (fr : ∀ t, ∀ i, (Σ j, Fin ((bb t).1 i j)) ≃ Fin (![a, a'] i))
    (gc : ∀ t, ∀ j, (Σ i, Fin ((bb t).1 i j)) ≃ Fin (tripSizes 1 (a + a' - 2) (a + a') j))
    (S : Fin (M + 1) → Submodule ℂ (Jacquet π (unipRad k (linePlace h))))
    (hS0 : S 0 = ⊥) (hStop : S (Fin.last M) = ⊤)
    (step : ∀ (x : Levi k (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j))) (s : Fin 3 → kˣ)
      (hx : ∀ j, x j = Matrix.GeneralLinearGroup.scalar _ (s j)) (t : Fin M),
      ∀ v ∈ S t.succ, jac (linePlace h) π x v - ((cellScalar (fr t) (gc t) (pairChar k ![a, a'] χ)
        ⟨x, mem_relParab_of_scalar (gc t) x s hx⟩ : ℂˣ) : ℂ) • v ∈ S t.castSucc) (f : V) :
    ∃ fa fb : V, f - fa - fb ∈ twKer π (unipRad k (linePlace h)) 1 ∧
      (∀ x : kˣ, π (leviEmb k (linePlace h) (firstBlockScalar k (a + a') x)) fa -
        ((χ 0 x : ℂ) * (absPow k ((a' : ℂ) / 2) x : ℂ)) • fa ∈ twKer π (unipRad k (linePlace h)) 1) ∧
      (∀ x : kˣ, π (leviEmb k (linePlace h) (firstBlockScalar k (a + a') x)) fb -
        ((χ 1 x : ℂ) * (absPow k ((a : ℂ) / 2) x : ℂ)) • fb ∈ twKer π (unipRad k (linePlace h)) 1) := by
  obtain ⟨ϖ, -, hϖ⟩ := GlobalTheory.CentralExponent.exists_nabs_lt_one k
  have hp0 : 0 < nabs k ϖ := nabs_pos' k ϖ
  let xT : Levi k (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j)) :=
    firstBlockScalar k (a + a') (ϖ ^ 2) * thirdBlockScalar k (a + a') ϖ
  let sT : Fin 3 → kˣ := fun j => (if j = 0 then ϖ ^ 2 else 1) * (if j = 2 then ϖ else 1)
  have hxT : ∀ j, xT j = Matrix.GeneralLinearGroup.scalar _ (sT j) := fun j => by
    simp only [xT, sT, Pi.mul_apply, firstBlockScalar_apply, thirdBlockScalar_apply, map_mul]
  let lam : Fin M → ℂ := fun t =>
    ((cellScalar (fr t) (gc t) (pairChar k ![a, a'] χ) ⟨xT, mem_relParab_of_scalar (gc t) xT sT hxT⟩ : ℂˣ) : ℂ)
  let nu : Fin M → kˣ → ℂ := fun t y =>
    ((cellScalar (fr t) (gc t) (pairChar k ![a, a'] χ)
      ⟨firstBlockScalar k (a + a') y, mem_relParab_of_scalar (gc t) _ _ (firstBlockScalar_apply (a + a') y)⟩ : ℂˣ) : ℂ)
  have hr : ∀ t (j : Fin 3), j ≠ 1 → (bb t).1 (rowOf a a' (bb t) j) j = 1 := fun t j hj => by
    rw [rowOf_spec a a' h (bb t) j hj]; simp
  have hlam : ∀ t, lam t = ((χ (rowOf a a' (bb t) 0) (ϖ ^ 2) : ℂ) *
      (absPow k ((1 - ((![a, a'] (rowOf a a' (bb t) 0) : ℕ) : ℂ)) / 2) (ϖ ^ 2) : ℂ)) *
      ((χ (rowOf a a' (bb t) 2) ϖ : ℂ) * (absPow k ((((![a, a'] (rowOf a a' (bb t) 2) : ℕ) : ℂ) - 1) / 2) ϖ : ℂ)) := by
    intro t
    have e : (⟨xT, mem_relParab_of_scalar (gc t) xT sT hxT⟩ : relParab k (gc t)) =
        ⟨firstBlockScalar k (a + a') (ϖ ^ 2), firstBlockScalar_mem_relParab (gc t) _⟩ *
          ⟨thirdBlockScalar k (a + a') ϖ, thirdBlockScalar_mem_relParab (gc t) _⟩ := rfl
    simp only [lam]
    rw [e, cellScalar_mul, Units.val_mul, cellScalar_positionOne_pair a a' χ (bb t) (fr t) (gc t) (ϖ ^ 2) _ (hr t 0 (by decide)),
      cellScalar_positionThree_pair a a' χ (bb t) (fr t) (gc t) ϖ _ h (hr t 2 (by decide))]
  have hnorm : ∀ t, ‖lam t‖ = nabs k ϖ ^ ((1 - ((![a, a'] (rowOf a a' (bb t) 0) : ℕ) : ℝ)) +
      (((![a, a'] (rowOf a a' (bb t) 2) : ℕ) : ℝ) - 1) / 2) := by
    intro t
    rw [hlam t, norm_mul, norm_mul, norm_mul, hun, hun, one_mul, one_mul, norm_absPow, norm_absPow,
      pow_two, nabs_mul', Real.rpow_add hp0]
    congr 1
    · rw [Real.mul_rpow hp0.le hp0.le, ← Real.rpow_add hp0]
      congr 1; simp
    · congr 1; simp
  have hinj : Function.Injective lam := by
    intro t s hts
    have h1 := congrArg norm hts
    rw [hnorm, hnorm] at h1
    have h2 := congrArg Real.log h1
    rw [Real.log_rpow hp0, Real.log_rpow hp0] at h2
    have hl : Real.log (nabs k ϖ) ≠ 0 := (Real.log_neg hp0 hϖ).ne
    obtain ⟨e0, e2⟩ := rows_eq_of_exp a a' haa _ _ _ _ (mul_right_cancel₀ hl h2)
    exact bb.injective (sizeMatrix_eq a a' h _ _ e0 e2)
  have hnu : ∀ t y, nu t y = (χ (rowOf a a' (bb t) 0) y : ℂ) *
      (absPow k ((1 - ((![a, a'] (rowOf a a' (bb t) 0) : ℕ) : ℂ)) / 2) y : ℂ) := fun t y =>
    cellScalar_positionOne_pair a a' χ (bb t) (fr t) (gc t) y _ (hr t 0 (by decide))
  obtain ⟨w, hw, hwe⟩ := chain_split_simultaneous_eigen M S hS0 hStop (jac (linePlace h) π xT)
    (fun y : kˣ => jac (linePlace h) π (firstBlockScalar k (a + a') y))
    (fun y => by
      show jac (linePlace h) π (firstBlockScalar k (a + a') y) * jac (linePlace h) π xT =
        jac (linePlace h) π xT * jac (linePlace h) π (firstBlockScalar k (a + a') y)
      rw [← map_mul, ← map_mul, firstBlockScalar_comm])
    lam hinj nu (fun t v hv => step xT sT hxT t v hv)
    (fun t y v hv => step _ _ (firstBlockScalar_apply (a + a') y) t v hv) (Submodule.Quotient.mk f)
  obtain ⟨fa, fb, h1, h2, h3⟩ := group_rows h π (fun t => rowOf a a' (bb t) 0)
    (fun i y => (χ i y : ℂ) * (absPow k ((1 - ((![a, a'] i : ℕ) : ℂ)) / 2) y : ℂ)) f w hw
    (fun t y => by rw [← hnu t y]; exact hwe t y)
  have hs : ∀ (i : Fin 2) (s : ℂ) (x : kˣ), (((a + a' : ℕ) : ℂ) - 1) / 2 + (1 - ((![a, a'] i : ℕ) : ℂ)) / 2 = s →
      (absPow k ((((a + a' : ℕ) : ℂ) - 1) / 2) x : ℂ) *
        ((χ i x : ℂ) * (absPow k ((1 - ((![a, a'] i : ℕ) : ℂ)) / 2) x : ℂ)) = (χ i x : ℂ) * (absPow k s x : ℂ) := by
    intro i s x hs
    rw [← hs, absPow_add, MonoidHom.mul_apply, Units.val_mul]
    ring
  refine ⟨fa, fb, h1, fun x => ?_, fun x => ?_⟩
  · rw [← hs 0 _ x (by simp; ring)]; exact h2 x
  · rw [← hs 1 _ x (by simp; ring)]; exact h3 x
end Geo
end GlobalTheory.JacLineSplit.Eigen
end
end

set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.Published.GeometricLemmaFiltration → ∀ (a a' : ℕ), a' < a → ∀ (h : 2 ≤ a + a') (χ : Fin 2 → kˣ →* ℂˣ),
    (∀ j, IsSmoothChar (χ j)) → (∀ j, IsUnitaryChar (χ j)) → ∀ f : IndAA k a a' χ, ∃ fa fb : IndAA k a a' χ,
      f - fa - fb ∈ lineKer k a a' h χ ∧
      (∀ x : kˣ, indAA k a a' χ (leviEmb k (linePlace h) (firstBlockScalar k (a + a') x)) fa -
        ((χ 0 x : ℂ) * (absPow k ((a' : ℂ) / 2) x : ℂ)) • fa ∈ lineKer k a a' h χ) ∧
      (∀ x : kˣ, indAA k a a' χ (leviEmb k (linePlace h) (firstBlockScalar k (a + a') x)) fb -
        ((χ 1 x : ℂ) * (absPow k ((a : ℂ) / 2) x : ℂ)) • fb ∈ lineKer k a a' h χ) := by
  intro k _ _ _ _ hG a a' haa h χ hsm hun f
  have hchar : IsSmoothChar (pairChar k ![a, a'] χ) := by
    unfold pairChar
    refine Finset.prod_induction _ IsSmoothChar (fun _ _ => IsSmoothChar.mul) ?_ fun j _ => ?_
    · unfold IsSmoothChar; simp
    · exact (hsm j).detChar.comp _ (continuous_apply j)
  obtain ⟨M, bb, fr, gc, S, h0, htop, step⟩ := Eigen.geo_chain (hG k) (pairPlace (N := a + a') ![a, a'] rfl)
    (linePlace h) (pairChar k ![a, a'] χ) hchar
  exact Eigen.split_of_chain a a' haa h χ hun (indAA k a a' χ) M bb fr gc S h0 htop step f
end _root_.GlobalTheory.T
