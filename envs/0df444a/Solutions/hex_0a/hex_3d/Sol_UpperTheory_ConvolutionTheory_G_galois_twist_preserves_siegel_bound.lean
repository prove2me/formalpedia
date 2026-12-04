-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.G.galois_twist_preserves_siegel_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:03:33.731375+00:00
-- url     : https://prove2.me/submissions/463d6a12-b55c-4de3-8c8b-3faae499b5de

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_d2.hex_ed.Def_Development_AutomorphicArithmetic_AdelicQuotients_OneLeEntryBoundOfBorelDiagonalDecomp
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsLowerEntryNeZeroOfNormCharpolyIrreducible
import Definitions.hex_86.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_GaloisTwistPreservesSiegelBound
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_21.hex_a2.Thm_GroundTheory_Automorphic_AutomorphicForm_height_eq_one_of_mem_maxCompact
import Theorems.hex_13.hex_1f.Thm_GroundTheory_Automorphic_AutomorphicForm_height_inv
import Theorems.hex_55.hex_99.Thm_GroundTheory_Automorphic_AutomorphicForm_height_mul_le
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_39.hex_74.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_heightConst
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_28.hex_6f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_div_le_of_siegel
import Theorems.hex_89.hex_42.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_height_le_normOne
import Theorems.hex_2c.hex_86.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_height_le_of_isCompact
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_53.hex_4d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_le_pow_mul_of_siegel
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_24.hex_2e.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_left
import Theorems.hex_4f.hex_4f.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_right
import Theorems.hex_08.hex_45.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraEquiv_apply
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_f7.hex_d3.Thm_GroundTheory_Automorphic_Reduction_infiniteProj_posIdele
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_d6.hex_e3.Thm_GroundTheory_Automorphic_Reduction_mem_adelicBorel
import Theorems.hex_ee.hex_2b.Thm_GroundTheory_Automorphic_Reduction_posIdele_finite
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_9a.hex_72.Thm_GroundTheory_Global_AdeleBaseChange_adeleTensorEquiv_tmul
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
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
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_82.hex_4c.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
import Theorems.hex_0f.hex_e2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
import Theorems.hex_90.hex_b7.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
import Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_2a.hex_05.Thm_UpperTheory_exists_lower_entry_ne_zero_of_norm_charpoly_irreducible
import Theorems.hex_da.hex_e4.Thm_UpperTheory_one_le_entry_bound_of_borel_diagonal_decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalProjection.ccStar_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_left
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_right
attribute [local simp] GroundTheory.Automorphic.HarishChandra.harishChandraEquiv_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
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
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


section
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing TensorProduct
private theorem real_fix {A : Type*} [NormedField A] [CharZero A] (e ψ : A →+* ℂ) (he : Isometry e) (hψ : Continuous ψ)
    (x : A) (s : ℝ) (hx : e x = (s : ℂ)) : ψ x = (s : ℂ) := by
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) s)
  choose u hu using hq
  have h1 : Filter.Tendsto (fun k => ((u k : ℚ) : ℂ)) Filter.atTop (nhds (s : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto s).comp hlim
    refine this.congr fun k => ?_
    simp [← hu k]
  have h2 : Filter.Tendsto (fun k => ((u k : ℚ) : A)) Filter.atTop (nhds x) := by
    rw [he.isEmbedding.isInducing.tendsto_nhds_iff, hx]
    refine h1.congr fun k => ?_
    simp
  have h3 := (hψ.tendsto x).comp h2
  refine tendsto_nhds_unique h3 (h1.congr fun k => ?_)
  simp
private theorem ext_pos {K : Type} [Field K] [NumberField K] (ρ : ℝ) (hρ : 0 < ρ) (w : InfinitePlace K) :
    InfinitePlace.Completion.extensionEmbedding w (((posIdele ρ hρ : IdeleGroup K) : 𝔸[K]).1 w) = (ρ : ℂ) := by
  rw [← IdeleGroup.coe_infiniteProj, infiniteProj_posIdele]
  show InfinitePlace.Completion.extensionEmbedding w (posRealElem w (ρ ^ w.mult)) = _
  unfold posRealElem
  split_ifs with hw
  · have hm : w.mult = 1 := by simp [InfinitePlace.mult, hw]
    rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw, hm, pow_one,
      ← InfinitePlace.Completion.ringEquivRealOfIsReal_apply, RingEquiv.apply_symm_apply]
  · have hm : w.mult = 2 := by simp [InfinitePlace.mult, hw]
    rw [← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply
      (InfinitePlace.not_isReal_iff_isComplex.1 hw), RingEquiv.apply_symm_apply, hm,
      Real.sqrt_sq hρ.le]
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem map_pos' (s : ℝ) (hs : 0 < s) :
    adeleMap F E ((posIdele (K := F) s hs : IdeleGroup F) : 𝔸[F]) = ((posIdele (K := E) s hs : IdeleGroup E) : 𝔸[E]) := by
  refine Prod.ext (funext fun w => ?_) ?_
  · apply (InfinitePlace.Completion.extensionEmbedding w).injective
    rw [ext_pos]
    change InfinitePlace.Completion.extensionEmbedding w
      (GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap (K := F) (L := E) ((posIdele (K := F) s hs : IdeleGroup F) : 𝔸[F]).1 w) = _
    rw [GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply]
    have := GroundTheory.Global.InfinitePlace.liesOver_comap (K := F) w
    have : CharZero (w.comap (algebraMap F E)).Completion := algebraRat.charZero _
    exact real_fix (InfinitePlace.Completion.extensionEmbedding (w.comap (algebraMap F E)))
      ((InfinitePlace.Completion.extensionEmbedding w).comp NumberField.LiesOver.completionMap)
      (InfinitePlace.Completion.isometry_extensionEmbedding _)
      ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
        NumberField.LiesOver.continuous_completionMap) _ s (ext_pos s hs _)
  · have h1 : ((posIdele (K := F) s hs : IdeleGroup F) : 𝔸[F]).2 = 1 := by
      refine DFunLike.ext _ _ fun v => ?_
      exact posIdele_finite s hs v
    have h2 : ((posIdele (K := E) s hs : IdeleGroup E) : 𝔸[E]).2 = 1 := by
      refine DFunLike.ext _ _ fun v => ?_
      exact posIdele_finite s hs v
    rw [h2]
    change finiteAdeleMap F E ((posIdele (K := F) s hs : IdeleGroup F) : 𝔸[F]).2 = 1
    rw [h1, map_one]
private theorem galAd_apply (σ : E ≃ₐ[F] E) (y : 𝔸[E]) : galAd σ y = σ • y := by
  have h : galAd σ = MulSemiringAction.toRingHom (E ≃ₐ[F] E) 𝔸[E] σ := by
    refine adeleRingHom_ext (K := F) (fun l => ?_) (fun a => ?_)
    · change adeleTensorEquiv F E (Algebra.TensorProduct.map (σ : E →ₐ[F] E) (AlgHom.id F 𝔸[F])
        ((adeleTensorEquiv F E).symm (algebraMap E 𝔸[E] l))) = σ • algebraMap E 𝔸[E] l
      rw [adeleTensorEquiv_symm_algebraMap, Algebra.TensorProduct.map_tmul, adeleTensorEquiv_tmul,
        AdeleBaseChange.smul_algebraMap, map_one, map_one, mul_one]
      rfl
    · change adeleTensorEquiv F E (Algebra.TensorProduct.map (σ : E →ₐ[F] E) (AlgHom.id F 𝔸[F])
        ((adeleTensorEquiv F E).symm (adeleMap F E a))) = σ • adeleMap F E a
      rw [adeleTensorEquiv_symm_adeleMap, Algebra.TensorProduct.map_tmul, adeleTensorEquiv_tmul,
        smul_adeleMap, map_one, map_one, one_mul]
      rfl
  rw [h]
  rfl
private theorem cont_gal (σ : E ≃ₐ[F] E) (n : ℕ) :
    Continuous (mapGL n (galAd σ) : AdelicGLn.AdelicGL E n → AdelicGLn.AdelicGL E n) := by
  have h : Continuous (galAd σ) := by
    rw [show (galAd σ : 𝔸[E] → 𝔸[E]) = fun y => σ • y from funext (galAd_apply σ)]
    exact continuous_const_smul σ
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Units.continuous_val.matrix_map h
  · exact Units.continuous_coe_inv.matrix_map h
private theorem gal_diag (σ : E ≃ₐ[F] E) (n : ℕ) (h : GL (Fin n) E) :
    mapGL n (galAd σ) (AdelicGLn.diagonal E n h) = AdelicGLn.diagonal E n (sigmaGL σ h) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change galAd σ (algebraMap E 𝔸[E] (h.1 i j)) = algebraMap E 𝔸[E] (σ (h.1 i j))
  rw [galAd_apply, AdeleBaseChange.smul_algebraMap]
private theorem gal_torus (σ : E ≃ₐ[F] E) (n : ℕ) (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    mapGL n (galAd σ) (diagUnits n (fun i => posIdele (K := E) (ρ i) (hρ i))) =
      diagUnits n (fun i => posIdele (K := E) (ρ i) (hρ i)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change galAd σ (Matrix.diagonal (fun i => ((posIdele (K := E) (ρ i) (hρ i) : IdeleGroup E) : 𝔸[E])) i j) =
    Matrix.diagonal (fun i => ((posIdele (K := E) (ρ i) (hρ i) : IdeleGroup E) : 𝔸[E])) i j
  rw [Matrix.diagonal_apply]
  split_ifs
  · rw [← map_pos' (F := F), galAd_apply, smul_adeleMap]
  · exact map_zero _
private theorem gal_borel (σ : E ≃ₐ[F] E) (n : ℕ) (b : AdelicGLn.AdelicGL E n)
    (hb : b ∈ (adelicBorel : Subgroup (AdelicGLn.AdelicGL E n))) :
    mapGL n (galAd σ) b ∈ (adelicBorel : Subgroup (AdelicGLn.AdelicGL E n)) := by
  rw [mem_adelicBorel] at hb ⊢
  intro i j hij
  change galAd σ (b.1 i j) = 0
  rw [hb hij, map_zero]
end
private theorem ratio_le {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → ρ j ≤ L * ρ i ∧ ρ i ≤ L * ρ j) (i j : Fin n) : ρ i / ρ j ≤ L ^ n := by
  have hL0 : 0 < L := by linarith
  have hm : max 1 (L⁻¹)⁻¹ = L := by rw [inv_inv, max_eq_right hL]
  rw [div_le_iff₀ (hρ j)]
  rcases le_total (j : ℕ) i with hij | hij
  · have := CuspidalSpectrum.le_pow_mul_of_siegel (ρ := ρ) (t := L⁻¹) (inv_pos.2 hL0) hρ
      (fun a b hab => by rw [inv_mul_le_iff₀ hL0]; exact (h a b hab).1) (i - j) j i (by omega)
    rw [hm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (hρ j).le)
  · have := CuspidalSpectrum.le_pow_mul_of_siegel (ρ := fun a => (ρ a)⁻¹) (t := L⁻¹) (inv_pos.2 hL0)
      (fun a => inv_pos.2 (hρ a))
      (fun a b hab => by
        rw [← mul_inv]; exact inv_anti₀ (hρ a) (h a b hab).2) (j - i) i j (by omega)
    rw [hm, inv_le_iff_one_le_mul₀' (hρ j), ← mul_assoc, ← div_eq_mul_inv, one_le_div (hρ i), mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (hρ j).le)
private theorem one_le_of_pow {x Q : ℝ} {d : ℕ} (hd : d ≠ 0) (hx : 0 ≤ x) (hQ : 1 ≤ Q) (h : 1 ≤ x ^ d * Q) : 1 ≤ x * Q := by
  rcases le_total x 1 with h1 | h1
  · exact h.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hx h1 hd) (by linarith))
  · exact one_le_mul_of_one_le_of_one_le h1 hQ
private theorem numeric_product_inequality {c u v w M₁ M₂ M₃ Y : ℝ} (hc : 1 ≤ c) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (h1 : u ≤ M₁) (h2 : v ≤ c * c * M₃ * Y) (h3 : w ≤ M₂) :
    1 ≤ (c * (u * v * w)) ^ 2 ∧ (c * (u * v * w)) ^ 2 ≤ (c * (M₁ * (c * c * M₃) * M₂)) ^ 2 * Y ^ 2 := by
  refine ⟨one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hu hv) hw)), ?_⟩
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc c * (u * v * w) ≤ c * (M₁ * (c * c * M₃ * Y) * M₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h1 h2 (by linarith) (by linarith)) h3 (by linarith)
          (mul_nonneg (by linarith) (by linarith))) (by linarith)
    _ = _ := by ring
private theorem numeric_degree_inequality {N T Q D Y H a b : ℝ} {d : ℕ} (hd : d ≠ 0) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hH : 1 ≤ H)
    (hHQ : H ≤ Q * Y ^ 2) (hD : N ^ 2 * T * Q ≤ D) (h : 1 ≤ (N ^ 2 * (T * (b / a))) ^ d * H) : a ≤ D * Y ^ 2 * b := by
  have h2 := one_le_of_pow hd (by positivity) hH h
  have h3 : 1 ≤ D * Y ^ 2 * b / a := by
    refine h2.trans ?_
    calc N ^ 2 * (T * (b / a)) * H ≤ N ^ 2 * (T * (b / a)) * (Q * Y ^ 2) :=
          mul_le_mul_of_nonneg_left hHQ (by positivity)
      _ = (N ^ 2 * T * Q) * (Y ^ 2 * b / a) := by ring
      _ ≤ D * (Y ^ 2 * b / a) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by ring
  rwa [one_le_div ha] at h3
end

set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing TensorProduct
open AutomorphicForm
namespace UpperTheory.ConvolutionTheory.G
theorem _root_.solution :
    G2 := by
  intro F E _ _ _ _ _ _ σ hσ n hn
  obtain ⟨ω, hω, hωB, t, ht, hsieg⟩ := exists_siegelSet (K := E) n
  obtain ⟨M₁, hM₁⟩ := CuspidalSpectrum.exists_height_le_of_isCompact hω
  obtain ⟨M₂, hM₂⟩ := CuspidalSpectrum.exists_height_le_of_isCompact (hω.image (cont_gal σ n))
  obtain ⟨M₃, hM₃⟩ := CuspidalSpectrum.exists_height_le_of_isCompact
    ((isCompact_maxCompact (K := E) (n := n)).image (cont_gal σ n))
  obtain ⟨C, hC0, hC⟩ := CuspidalSpectrum.exists_height_le_normOne hω
  set c := heightConst E n with hc
  have hc1 : 1 ≤ c := one_le_heightConst
  set T := max 1 t⁻¹ ^ (2 * n) with hT
  have hT0 : 0 < T := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  set Q := (c * (M₁ * (c * c * M₃) * M₂)) ^ 2 with hQ
  set D := max (max 1 t⁻¹) ((n : ℝ) ^ 2 * T * Q) with hD
  have hD1 : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  set e := 2 * Fintype.card (InfinitePlace E) with he
  refine ⟨C * D ^ (n * e), 2 * (n * e), ?_⟩
  intro μ _ θ hθ f Y hY hf hEll x hx
  obtain ⟨γ, hγ⟩ : ∃ γ : Gam E n, f (x⁻¹ * (γ : G1 E n) * θ.e x) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hx (finsum_eq_zero_of_forall_eq_zero hne)
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : GL (Fin n) E, AdelicGLn.diagonal E n δ₀ = ((γ : G1 E n) : AdelicGLn.AdelicGL E n) := γ.2
  obtain ⟨g, b, hb, _, ⟨ρ, hρ, hρt, rfl⟩, k, hk, hg⟩ := hsieg (x : AdelicGLn.AdelicGL E n)
  set a := diagUnits n (fun i => posIdele (K := E) (ρ i) (hρ i)) with ha
  set y : G1 E n := x⁻¹ * (γ : G1 E n) * θ.e x with hy
  let g₁ : Gam E n := ⟨⟨AdelicGLn.diagonal E n g, rationalGL_le_normOneGL ⟨g, rfl⟩⟩, ⟨g, rfl⟩⟩
  set x' : G1 E n := (g₁ : G1 E n) * x with hx'
  have hx'v : (x' : AdelicGLn.AdelicGL E n) = AdelicGLn.diagonal E n g * x := rfl
  set δ : GL (Fin n) E := g * δ₀ * (sigmaGL σ g)⁻¹ with hδ
  have hyv : (y : AdelicGLn.AdelicGL E n) = (x' : AdelicGLn.AdelicGL E n)⁻¹ * AdelicGLn.diagonal E n δ *
      mapGL n (galAd σ) (x' : AdelicGLn.AdelicGL E n) := by
    rw [hx'v, hδ, map_mul, map_mul, map_mul, map_inv, gal_diag, hδ₀, ← hθ x, hy]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  obtain ⟨p, hp, hpc⟩ := hEll δ x' y hyv hγ
  have hyY := hf y hγ
  set m := k * (y : AdelicGLn.AdelicGL E n) * (mapGL n (galAd σ) k)⁻¹ with hm
  have hdec : AdelicGLn.diagonal E n δ = b * a * m * a⁻¹ * (mapGL n (galAd σ) b)⁻¹ := by
    rw [hm, hyv, hx'v, hg, map_mul (mapGL n (galAd σ)), map_mul (mapGL n (galAd σ)), ha, gal_torus]
    group
  have hb1 := hM₁ b hb
  have hb2 : AutomorphicForm.height (mapGL n (galAd σ) b)⁻¹ ≤ M₂ := by rw [height_inv]; exact hM₂ _ ⟨b, hb, rfl⟩
  have hk3 : AutomorphicForm.height (mapGL n (galAd σ) k)⁻¹ ≤ M₃ := by rw [height_inv]; exact hM₃ _ ⟨k, hk, rfl⟩
  have hM1 : 1 ≤ M₁ := (one_le_height _).trans hb1
  have hM3 : 1 ≤ M₃ := (one_le_height _).trans hk3
  have hm1 : AutomorphicForm.height m ≤ c * c * M₃ * Y := by
    have h1 : AutomorphicForm.height (k * (y : AdelicGLn.AdelicGL E n)) ≤ c * Y := by
      refine (height_mul_le _ _).trans ?_
      rw [height_eq_one_of_mem_maxCompact hk, mul_one]
      exact mul_le_mul_of_nonneg_left hyY (by linarith)
    refine (height_mul_le _ _).trans ?_
    calc c * AutomorphicForm.height (k * (y : AdelicGLn.AdelicGL E n)) * AutomorphicForm.height (mapGL n (galAd σ) k)⁻¹
        ≤ c * (c * Y) * M₃ := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) hk3 (height_pos _).le
          (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      _ = _ := by ring
  obtain ⟨hH1, hHQ⟩ := numeric_product_inequality hc1 (one_le_height _) (one_le_height _) (one_le_height _) hb1 hm1 hb2
  have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
  have hL : 1 ≤ D * Y ^ 2 := one_le_mul_of_one_le_of_one_le hD1 hY2
  have hrat := ratio_le hρ hL fun i j hij => by
    have hi := hρ i
    have hj := hρ j
    constructor
    · have h1 : ρ j ≤ t⁻¹ * ρ i := by rw [le_inv_mul_iff₀ ht]; exact hρt i j hij
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hi.le)
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_mul_of_one_le_right (by linarith) hY2)
    · have hr : 0 < (j : ℕ) := by omega
      have hi' : (⟨(j : ℕ) - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      obtain ⟨i', j', hi'r, hj'r, hne⟩ := UpperTheory.exists_lower_entry_ne_zero_of_norm_charpoly_irreducible F E σ hσ n δ p hp hpc j hr j.2
      have h1 := UpperTheory.one_le_entry_bound_of_borel_diagonal_decomp E n δ b (mapGL n (galAd σ) b)⁻¹ m (hωB hb) (inv_mem (gal_borel σ n b (hωB hb))) ρ hρ j
        (T * (ρ j / ρ i)) (mul_pos hT0 (div_pos hj hi)) (fun u v hu hv => by
          have := CuspidalSpectrum.div_le_of_siegel ht hρ hρt hr j.2 (i := u) (j := v) ⟨hu, hv⟩
          rwa [hi'] at this) hdec i' j' hi'r hj'r hne
      exact numeric_degree_inequality Module.finrank_pos.ne' hT0 hi hj hH1 hHQ (le_max_right _ _) h1
  have hfin := hC b hb ρ hρ k hk x' x'.2 (hx'v.trans hg) _ (one_le_pow₀ hL) hrat
  have hq : qht x ≤ AutomorphicForm.height (x' : AdelicGLn.AdelicGL E n) :=
    ciInf_le (f := fun γ : Gam E n => AutomorphicForm.height (((γ : G1 E n) * x : G1 E n) : AdelicGLn.AdelicGL E n))
      ⟨1, by rintro _ ⟨γ, rfl⟩; exact one_le_height _⟩ g₁
  refine (hq.trans hfin).trans (le_of_eq ?_)
  rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc]
end UpperTheory.ConvolutionTheory.G
