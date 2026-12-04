-- Prove2me | solution 1 for RootFieldNumerics.Ref.exists_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:10:41.280775+00:00
-- url     : https://prove2.me/submissions/6cf97362-3ecd-48ed-b030-ad7dad39a3de

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_47.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermLineOfLocalSmooth
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
import Theorems.hex_14.hex_38.Thm_RootFieldNumerics_Ref_Flat_mem_ptsOver
import Theorems.hex_a7.hex_8b.Thm_RootFieldNumerics_Ref_Flat_exists_flat
import Theorems.hex_16.hex_0a.Thm_RootFieldNumerics_Ref_Flat_val_ne_of_integral
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_55.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isSmoothHerm_pull
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mem_mcPts_restr
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_4a.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_exists_locRing_val
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_11.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_a
import Theorems.hex_e9.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_h
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e3.hex_2c.Thm_GroundTheory_Automorphic_SqNorm_mul
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_17.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_rename__51c612259e66
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_35.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegreePositive_pos_40860eca4d99
import Theorems.hex_1a.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_add_3c6070472861
import Theorems.hex_15.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_congr_d5bce3c2f1d6
import Theorems.hex_bd.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_mul_3fcb817ee60b
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_d6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
import Theorems.hex_80.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_mul_92bf88d9b073
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_e4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_mul_mem_323ba13dbf17
import Theorems.hex_26.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_mem_3103602d55ab
import Theorems.hex_6c.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_isSmoothHerm_pull_5a64331131e6
import Theorems.hex_9c.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_pull_c9953dbb0544
import Theorems.hex_b2.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_isSmoothHerm_pull_a18a49e18ba9
import Theorems.hex_01.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IsDegZeroSmooth_mul_ac2f2d59f4e1
import Theorems.hex_90.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ChartInvertible_mul_6cd6215982f3
import Theorems.hex_56.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_pos_6be530f4ed5d
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
namespace RootFieldNumerics.Ref
theorem _root_.solution {K₀ K : Type} [Fintype K₀] [Fintype K] [DecidableEq K] {ι₀ : K₀ → Type}
    {ι : K → Type} [∀ k, Fintype (ι₀ k)] [∀ k, Fintype (ι k)] {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]
    (y₀ : (Σ k, ι₀ k) → Ω₀) (y : (Σ k, ι k) → Ω) (i : Ω₀ →+* Ω) {κ : K₀ → K} {v : (Σ k, ι₀ k) → Σ k, ι k}
    (hv : IsBlockMap κ v) (hy : ∀ p, y (v p) = i (y₀ p)) {D : ℕ} (hA : IsArithVar (mCoordIdeal y) (D + 1))
    (A : HermLine ι₀) (hAs : IsSmoothHerm A) {m l : ℕ} (s : Fin l → Ω₀)
    (hs : ∀ j, s j ∈ chartLatNm y₀ (fun k => m * A.a k - 1) 1)
    (hs' : ∀ z ∈ Small.ptsOver ℂ (mCoordIdeal y₀),
      ∃ (j : Fin l) (val : ℂ), val ≠ 0 ∧ Small.HasVal y₀ (fun k => m * A.a k - 1) (s j) z val)
    (ks : K) (hks : ks ∉ Set.range κ) (e : Fin l ≃ ι ks) (he : ∀ j, y ⟨ks, e j⟩ = i (s j)) (n : ℕ) :
    ∃ H : HermLine ι, IsSmoothHerm H ∧ H.a = (n : ℤ) • (pullDeg κ 1 + Pi.single ks 1) ∧
      ∀ (J : Ideal (MRing ι)) (R : AnLogRes (mCoordIdeal y) J D),
        PB.SamePot R.A Set.univ (potOf R H) ((potOf R (pullHerm hv A)).rsmul ((n : ℝ) * m)) := by
  classical
  have hP : IsMultiHomogIdeal (mCoordIdeal y) := hA.2.1.2.1
  have hren : ∀ f : MRing ι₀, aeval y (rename v f) = i (aeval y₀ f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, rename_X, aeval_X, hy]
  have hle : mCoordIdeal y₀ ≤ imageZ v (mCoordIdeal y) := by
    intro f hf
    let Φ : MvPolynomial K₀ Ω₀ →+* MvPolynomial K Ω :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp i) fun k => MvPolynomial.X (κ k)
    have key : ∀ f : MRing ι₀, mConeMap y (rename v f) = Φ (mConeMap y₀ f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp [mConeMap, Φ]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p n hp =>
        simp only [map_mul, hp, rename_X]
        congr 1
        simp [mConeMap, Φ, hy, hv.2.2.1]
    have hf' : mConeMap y₀ f = 0 := hf
    show mConeMap y (rename v f) = 0
    rw [key, hf', map_zero]
  set a₀ : K₀ → ℤ := fun k => m * A.a k - 1 with ha₀
  have hprod : ∀ {G : Type} [Field G] (x : K → G) (b : K₀ → ℤ), ∏ k, x k ^ pullDeg κ b k = ∏ k, x (κ k) ^ b k := by
    intro G _ x b
    symm
    refine Finset.prod_of_injOn κ hv.1.injOn (by simp) (fun k _ hk => ?_) fun k _ => ?_
    · rw [pullDeg, Function.extend_apply' _ _ _ (by simpa using hk)]
      simp
    · rw [pullDeg, hv.1.extend_apply]
  have hcov : ∀ z ∈ mcPts (mCoordIdeal y), ∃ d, Flat.Rep y (pullDeg κ a₀) ks d ∧ Flat.NZ d z := by
    intro z hz
    have hz₀ := Chg.mem_mcPts_restr hv hle hz
    obtain ⟨j, val, hval, dg, dh, g, h, hg, hh, hd, e1, e2, e3⟩ := hs' _ (Flat.mem_ptsOver hz₀)
    have hG := Chg.DegBlock.isMultiHomog_rename' hv hg
    have hH := Chg.DegBlock.isMultiHomog_rename' hv hh
    have hD : ∀ k, ((Function.extend κ dg 0 k : ℕ) : ℤ) = (Function.extend κ dh 0 k : ℕ) + pullDeg κ a₀ k := by
      intro k
      by_cases hk : ∃ b, κ b = k
      · obtain ⟨b, rfl⟩ := hk
        simp only [pullDeg, hv.1.extend_apply]
        exact hd b
      · simp [pullDeg, Function.extend_apply' _ _ _ hk]
    have hE : aeval y (rename v g) = y ⟨ks, e j⟩ * aeval y (rename v h) := by
      rw [hren, hren, e1, map_mul, he]
    have z2 : aeval z (rename v h) ≠ 0 := by rw [aeval_rename]; exact e2
    have z3 : aeval z (rename v g) = val * aeval z (rename v h) := by
      rw [aeval_rename, aeval_rename]; exact e3
    refine ⟨⟨e j, rename v g, rename v h⟩, ⟨_, _, hG, hH, hD, hE⟩, ?_, by rw [z3]; exact mul_ne_zero hval z2, z2⟩
    obtain ⟨W, φ, hφ, hW1, hW2⟩ := LocVal.exists_locRing_val K ι Ω y z (Flat.mem_ptsOver hz)
    choose C hC using hz.1
    have hyC : ∀ q, z q ≠ 0 → y q ≠ 0 := fun q hq h0 => by
      apply hq
      have hm : (X q : MRing ι) ∈ mCoordIdeal y := by
        show mConeMap y (X q) = 0
        simp [mConeMap, h0]
      simpa using hz.2 _ hm
    have hC₀ : ∀ k : K₀, ∃ b : ι₀ k, v ⟨k, b⟩ = ⟨κ k, C (κ k)⟩ := fun k => by
      obtain ⟨⟨pk, pi⟩, hp⟩ := hv.2.2.2 ⟨κ k, C (κ k)⟩ ⟨k, rfl⟩
      have h2 : pk = k := hv.1 (by rw [← hv.2.2.1 ⟨pk, pi⟩, hp])
      subst h2
      exact ⟨pi, hp⟩
    choose C₀ hC₀ using hC₀
    have hy₀ : ∀ k, y₀ ⟨k, C₀ k⟩ ≠ 0 := fun k h0 => hyC _ (hC (κ k)) (by rw [← hC₀, hy, h0, map_zero])
    obtain ⟨w1, w2⟩ := hW2 (pullDeg κ a₀) (y ⟨ks, e j⟩) val C ⟨_, _, _, _, hG, hH, hD, hE, z2, z3⟩ hC
    obtain ⟨r1, r2⟩ := hW1 ks (C ks) (e j) (hC ks)
    have hint : IsIntegral (chartRingZ y₀ C₀) _ := hs (e.symm (C ks)) C₀ hy₀
    letI : Algebra (chartRingZ y₀ C₀) Ω := (i.comp (chartRingZ y₀ C₀).val.toRingHom).toAlgebra
    let i' : Ω₀ →ₐ[chartRingZ y₀ C₀] Ω := { i with commutes' := fun _ => rfl }
    have hint' := hint.map i'
    have hAW : ∀ x : chartRingZ y₀ C₀, algebraMap (chartRingZ y₀ C₀) Ω x ∈ W := by
      rintro ⟨x, hx⟩
      show i x ∈ W
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨⟨k, b⟩, rfl⟩ := hx
        rw [map_div₀, ← hy, ← hy, hC₀]
        have hq := hv.2.2.1 ⟨k, b⟩
        generalize v ⟨k, b⟩ = q at hq
        obtain ⟨k', b'⟩ := q
        simp only at hq
        subst hq
        exact (hW1 _ _ b' (hC _)).1
      | algebraMap r => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
    have heq : y ⟨ks, e j⟩ / y ⟨ks, C ks⟩ *
        i' (s (e.symm (C ks)) * ∏ k, y₀ ⟨k, C₀ k⟩ ^ (-(((1 : ℕ) : ℤ) * a₀ k))) =
        y ⟨ks, e j⟩ * ∏ k, y ⟨k, C k⟩ ^ (-pullDeg κ a₀ k) := by
      have q1 : i (s (e.symm (C ks))) = y ⟨ks, C ks⟩ := by rw [← he, Equiv.apply_symm_apply]
      have q2 : ∏ k, y ⟨k, C k⟩ ^ (-pullDeg κ a₀ k) = ∏ k, i (y₀ ⟨k, C₀ k⟩) ^ (-a₀ k) := by
        simp only [zpow_neg, Finset.prod_inv_distrib]
        rw [hprod (fun k => y ⟨k, C k⟩) a₀]
        simp only [← hy, hC₀]
      show _ * i _ = _
      rw [map_mul, map_prod, q1, q2, ← mul_assoc, div_mul_cancel₀ _ (hyC _ (hC ks))]
      simp only [map_zpow₀, Nat.cast_one, one_mul]
    have key := Flat.val_ne_of_integral W φ hφ hAW r1 hint' (heq ▸ w1) (by
      intro h0
      apply hval
      rw [← w2]
      have : φ ⟨_, w1⟩ = 0 := by
        rw [← h0]
        congr 2
        exact heq.symm
      rw [this, zero_mul])
    show z ⟨ks, e j⟩ ≠ 0
    rw [← r2]
    exact mul_ne_zero key (hC ks)
  obtain ⟨T, hT, hTa, hTf⟩ := Flat.exists_flat y hP (pullDeg κ a₀) ks hcov
  have hpA := Chg.isSmoothHerm_pull hv hAs
  refine ⟨PB.combLine ![pullHerm hv A, T] ![((n * m : ℕ) : ℤ), (n : ℤ)], ?_, ?_, ?_⟩
  · have : (PB.combLine ![pullHerm hv A, T] ![((n * m : ℕ) : ℤ), (n : ℤ)]).h =
        fun z => (pullHerm hv A).h z ^ (n * m) * T.h z ^ n := by
      funext z
      simp only [PB.combLine_h, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast]
    unfold IsSmoothHerm
    rw [this]
    exact (ContDiffOn.pow hpA _).mul (ContDiffOn.pow hT _)
  · funext k
    simp only [PB.combLine_a, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hTa]
    show _ * pullDeg κ A.a k + _ = _
    by_cases hk : ∃ b, κ b = k
    · obtain ⟨b, rfl⟩ := hk
      simp only [pullDeg, hv.1.extend_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, ha₀, Pi.one_apply, smul_eq_mul]
      push_cast
      ring
    · simp [pullDeg, Function.extend_apply' _ _ _ hk]
  · intro J R x _
    obtain ⟨V, oV, mV, G, hG, eG⟩ := hTf D J R x trivial
    refine ⟨V ∩ R.U x, oV.inter (R.isOpen_U x), ⟨mV, R.mem_U x⟩, fun w => ((n : ℝ) : ℂ) * G w, ?_, ?_⟩
    · rintro j z ⟨hz, hz', -⟩
      exact analyticAt_const.mul (hG j z ⟨hz, hz'⟩)
    · rintro w ⟨w1, w2⟩
      have hw := (R.mem x w w2).1
      have E : Real.log (T.h (R.lift x w)) - 0 = (G w).re := eG w w1
      show Real.log ((PB.combLine ![pullHerm hv A, T] ![((n * m : ℕ) : ℤ), (n : ℤ)]).h (R.lift x w)) -
        (n : ℝ) * m * Real.log ((pullHerm hv A).h (R.lift x w)) = _
      simp only [PB.combLine_h, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast]
      rw [Real.log_mul (pow_ne_zero _ ((pullHerm hv A).pos _ hw).ne') (pow_ne_zero _ (T.pos _ hw).ne'),
        Real.log_pow, Real.log_pow, Complex.re_ofReal_mul, ← E]
      push_cast
      ring
end RootFieldNumerics.Ref
