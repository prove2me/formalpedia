-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.heckify
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:52:32.644253+00:00
-- url     : https://prove2.me/submissions/9226b7fc-9440-4e74-b298-a588a9f66e75

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_fe.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_TypeFin
import Definitions.hex_16.hex_b9.Def_GroundTheory_AutomorphicForms_GKModules_ParametricIntegral
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_07.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_Heckify
import Theorems.hex_02.hex_3d.Thm_GroundTheory_Automorphic_Adele2_continuous_finPart
import Theorems.hex_c6.hex_58.Thm_GroundTheory_Automorphic_Adele2_continuous_infPart
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_7b.hex_b3.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_coe_compr_apply
import Theorems.hex_cf.hex_e5.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lE
import Theorems.hex_5e.hex_59.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lEi
import Theorems.hex_82.hex_e3.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lF
import Theorems.hex_9e.hex_18.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lFi
import Theorems.hex_f1.hex_e0.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lH
import Theorems.hex_d3.hex_36.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lHi
import Theorems.hex_4b.hex_57.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK0
import Theorems.hex_41.hex_81.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK1
import Theorems.hex_2c.hex_02.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZ
import Theorems.hex_84.hex_2f.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZi
import Theorems.hex_57.hex_46.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_tC
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_eb.hex_91.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_carrier_ofIrreducible
import Theorems.hex_2f.hex_28.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_carrier_ofSummand
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_3e.hex_b8.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_zero
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_9b.hex_4d.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_archMatOfComps
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_19.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_mul_finEmb_comm
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_bb.hex_50.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_archMatOfComps
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9a.hex_26.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_add
import Theorems.hex_7c.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_smul
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_11.hex_01.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_mul_finiteEmbedding_comm
import Theorems.hex_08.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_retractOne
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_6f.hex_57.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul_finEmb
import Theorems.hex_71.hex_ee.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retract_infEmb
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
import Theorems.hex_8b.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeModular
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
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
import Theorems.hex_c7.hex_e0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_add
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_53.hex_7d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_dualComp
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_af.hex_4b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coeffLin_apply
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_5d.hex_8c.Thm_GroundTheory_Automorphic_RestrictedTensor_IsStable_mono
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Whittaker_BiEquivariantSigmaInvariant_inv
import Theorems.hex_07.hex_c4.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_smul
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_Whittaker_coe_pullL
import Theorems.hex_25.hex_cf.Thm_GroundTheory_Automorphic_Whittaker_sigmaRes_apply
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_8c.hex_17.Thm_GroundTheory_Automorphic_contDiff_integral_of_iteratedFDeriv
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_82.hex_4c.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
import Theorems.hex_0f.hex_e2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
import Theorems.hex_90.hex_b7.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
import Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_4d.hex_36.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_59.hex_cd.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_typeFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.KT.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lE
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lEi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lF
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lFi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lH
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lHi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK0
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK1
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZ
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_tC
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofIrreducible
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofSummand
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.archQuad_zero
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalProjection.ccStar_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.quotFun_mk
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeCusp
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeModular
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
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
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coeffLin_apply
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
attribute [local simp] GroundTheory.Automorphic.Whittaker.coe_pullL
attribute [local simp] GroundTheory.Automorphic.Whittaker.sigmaRes_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


section
section Lie
open MeasureTheory Set Filter Topology GroundTheory.Automorphic
open scoped ContDiff Manifold
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
private theorem partial_iter {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {Φ : P × Q → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (k : ℕ) :
    Continuous fun p : P × Q => iteratedFDeriv ℝ k (fun Y => Φ (Y, p.2)) p.1 := by
  set L := ContinuousLinearMap.inl ℝ P Q
  have hH : Continuous fun q : P × Q =>
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L) (iteratedFDeriv ℝ k Φ q) :=
    (ContinuousLinearMap.continuous _).comp (hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  convert hH using 2 with p
  obtain ⟨Y, Z⟩ := p
  have e : (fun Y => Φ (Y, Z)) = (fun w => Φ (w + (0, Z))) ∘ L := by
    funext Y; simp [L]
  have hZ : ContDiff ℝ ∞ fun w : P × Q => Φ (w + (0, Z)) := hΦ.comp (contDiff_id.add contDiff_const)
  simp only
  rw [e, L.iteratedFDeriv_comp_right hZ Y (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  simp [L]
private theorem chart_form {f : G → ℂ} (hf : h.IsSmoothFun f) (q₀ r₀ : G) :
    ContDiff ℝ ∞ fun p : 𝔤 × 𝔤 × 𝔤 => f (q₀ * h.expG p.2.1 * h.expG p.1 * (r₀ * h.expG p.2.2)) := by
  letI := h.chartedSpace
  haveI := h.lieGroup ∞
  have hm : ContMDiff 𝓘(ℝ, 𝔤 × 𝔤 × 𝔤) 𝓘(ℝ, 𝔤) ∞
      fun p : 𝔤 × 𝔤 × 𝔤 => q₀ * h.expG p.2.1 * h.expG p.1 * (r₀ * h.expG p.2.2) :=
    ((contMDiff_const.mul (h.contMDiff_expG_comp (contDiff_fst.comp contDiff_snd))).mul
      (h.contMDiff_expG_comp contDiff_fst)).mul
      (contMDiff_const.mul (h.contMDiff_expG_comp (contDiff_snd.comp contDiff_snd)))
  exact (ContMDiff.comp (I' := 𝓘(ℝ, 𝔤)) hf hm).contDiff
private theorem smooth_slice {f : G → ℂ} (hf : h.IsSmoothFun f) (q r : G) :
    ContDiff ℝ ∞ fun Y : 𝔤 => f (q * h.expG Y * r) := by
  have := (chart_form h hf q r).comp (contDiff_id.prodMk (contDiff_const (c := ((0 : 𝔤), (0 : 𝔤)))))
  simpa [Function.comp_def, h.expG_zero] using this
private theorem two_param {f : G → ℂ} (hf : h.IsSmoothFun f) (k : ℕ) :
    Continuous fun p : 𝔤 × G × G => iteratedFDeriv ℝ k (fun Y => f (p.2.1 * h.expG Y * p.2.2)) p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨Y₀, q₀, r₀⟩
  letI := h.chartedSpace
  have hq : q₀ ∈ (h.chart q₀).source := mem_chart_source 𝔤 q₀
  have hr : r₀ ∈ (h.chart r₀).source := mem_chart_source 𝔤 r₀
  have hc := partial_iter (chart_form h hf q₀ r₀) k
  have hev : (fun p : 𝔤 × G × G => iteratedFDeriv ℝ k (fun Y => f (p.2.1 * h.expG Y * p.2.2)) p.1) =ᶠ[𝓝 (Y₀, q₀, r₀)]
      fun p => iteratedFDeriv ℝ k (fun Y => f (q₀ * h.expG (h.chart q₀ p.2.1) * h.expG Y *
        (r₀ * h.expG (h.chart r₀ p.2.2)))) p.1 := by
    filter_upwards [prod_mem_nhds univ_mem (prod_mem_nhds ((h.chart q₀).open_source.mem_nhds hq)
      ((h.chart r₀).open_source.mem_nhds hr))] with p hp
    rw [show q₀ * h.expG (h.chart q₀ p.2.1) = p.2.1 from (h.chart q₀).left_inv hp.2.1,
      show r₀ * h.expG (h.chart r₀ p.2.2) = p.2.2 from (h.chart r₀).left_inv hp.2.2]
  refine ContinuousAt.congr ?_ hev.symm
  exact hc.continuousAt.comp (f := fun p : 𝔤 × G × G => (p.1, h.chart q₀ p.2.1, h.chart r₀ p.2.2))
    (continuousAt_fst.prodMk ((((h.chart q₀).continuousAt hq).comp (continuousAt_fst.comp continuousAt_snd)).prodMk
      (((h.chart r₀).continuousAt hr).comp (continuousAt_snd.comp continuousAt_snd))))
private theorem smooth_family {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ρ : Measure S) [IsFiniteMeasure ρ] {f : S → G → ℂ}
    (hf : ∀ s, h.IsSmoothFun (f s))
    (hl : ∀ s₀, ∃ β : S → G, Continuous β ∧ ∀ᶠ s in 𝓝 s₀, ∀ A, f s A = f s₀ (A * β s))
    {w : S → ℂ} (hw : Continuous w) {q r : S → G} (hq : Continuous q) (hr : Continuous r) :
    h.IsSmoothFun fun A => ∫ s, w s * f s (q s * A * r s) ∂ρ := by
  rw [h.isSmoothFun_iff]
  intro g
  let F : 𝔤 → S → ℂ := fun Y s => w s * f s (q s * (g * h.expG Y) * r s)
  refine contDiff_integral_of_iteratedFDeriv F (fun s => ?_) (fun k => ?_) (fun Y₀ => ?_)
  · have := smooth_slice h (hf s) (q s * g) (r s)
    exact contDiff_const.mul (by simpa only [mul_assoc] using this)
  · rw [continuous_iff_continuousAt]
    rintro ⟨Y₀, s₀⟩
    obtain ⟨β, hβ, hev₀⟩ := hl s₀
    have hc := two_param h (hf s₀) k
    have hev : (fun p : 𝔤 × S => ParamIntegral.iter F k p.1 p.2) =ᶠ[𝓝 (Y₀, s₀)] fun p => w p.2 •
        iteratedFDeriv ℝ k (fun Y => f s₀ (q p.2 * g * h.expG Y * (r p.2 * β p.2))) p.1 := by
      filter_upwards [prod_mem_nhds univ_mem hev₀] with p hp
      have hF : (fun Y => F Y p.2) = fun Y => w p.2 • f s₀ (q p.2 * g * h.expG Y * (r p.2 * β p.2)) := by
        funext Y
        simp only [F, smul_eq_mul]
        rw [hp.2]
        simp only [mul_assoc]
      rw [ParamIntegral.iter, hF]
      exact iteratedFDeriv_const_smul_apply' ((smooth_slice h (hf s₀) _ _).contDiffAt.of_le (by exact_mod_cast le_top))
    refine ContinuousAt.congr ?_ hev.symm
    refine Continuous.continuousAt ?_
    exact (hw.comp continuous_snd).smul (hc.comp (continuous_fst.prodMk
      (((hq.comp continuous_snd).mul continuous_const).prodMk ((hr.comp continuous_snd).mul (hβ.comp continuous_snd)))))
  · exact ⟨univ, univ_mem, univ, isCompact_univ, fun _ _ _ h => absurd trivial h⟩
end Lie
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
section Adel
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
private theorem retract_self (z : G1 K n) : retractOne (z : AdelicGLn.AdelicGL K n) = z := by
  ext1
  rw [coe_retractOne, (mem_normOneGL_iff_detModule).1 z.2, map_one, inv_one, mul_one]
private theorem dec_near (x₀ : G1 K n) (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n))) :
    ∀ᶠ y in 𝓝 x₀, ∃ u ∈ U, y = archP K n (infPart K n ((y * x₀⁻¹ : G1 K n) : AdelicGLn.AdelicGL K n)) * finOne K n u * x₀ := by
  have hc : Continuous fun y : G1 K n => finPart K n ((y * x₀⁻¹ : G1 K n) : AdelicGLn.AdelicGL K n) :=
    continuous_finPart.comp (continuous_subtype_val.comp (continuous_id.mul continuous_const))
  have ho : IsOpen ((finOpenSubgroup U hU : OpenSubgroup _) : Set (AdelicGLn.FiniteAdelicGL K n)) :=
    (finOpenSubgroup U hU).isOpen
  have h1 : (1 : AdelicGLn.FiniteAdelicGL K n) ∈ ((finOpenSubgroup U hU : OpenSubgroup _) : Set (AdelicGLn.FiniteAdelicGL K n)) :=
    (finOpenSubgroup U hU).one_mem
  filter_upwards [(ho.preimage hc).mem_nhds (by simpa using h1)] with y hy
  obtain ⟨u, hu, e⟩ : ∃ u ∈ U, ((u : AdelicGLn.integralFiniteGL K n) : AdelicGLn.FiniteAdelicGL K n) =
      finPart K n ((y * x₀⁻¹ : G1 K n) : AdelicGLn.AdelicGL K n) := by
    obtain ⟨u, hu, e⟩ := hy
    exact ⟨u, hu, e⟩
  refine ⟨u, hu, ?_⟩
  set z : G1 K n := y * x₀⁻¹ with hz
  have h2 := retractOne_mul_finEmb (infEmb K n (infPart K n (z : AdelicGLn.AdelicGL K n))) u.2
  have e' : infEmb K n (infPart K n (z : AdelicGLn.AdelicGL K n)) * finEmb K n (u : AdelicGLn.FiniteAdelicGL K n) =
      (z : AdelicGLn.AdelicGL K n) := by
    rw [e, infEmb_infPart_mul_finEmb_finPart]
  rw [e', retract_self, retract_infEmb] at h2
  rw [show archP K n (infPart K n (z : AdelicGLn.AdelicGL K n)) * finOne K n u = z from h2.symm, hz]
  simp
private theorem slide {b : G1 K n → ℂ} {U : Subgroup (AdelicGLn.integralFiniteGL K n)}
    (hinv : ∀ u ∈ U, ∀ x, b (finOne K n u * x) = b x) (B β : archGroup K n) {u : AdelicGLn.integralFiniteGL K n}
    (hu : u ∈ U) (x : G1 K n) :
    b (archP K n B * (archP K n β * finOne K n u * x)) = b (archP K n (B * β) * x) := by
  rw [map_mul, ← hinv u hu (archP K n B * archP K n β * x)]
  congr 1
  rw [archimedeanProjection_mul_finiteEmbedding_comm β u, mul_assoc (finOne K n u), ← mul_assoc (archP K n B), archimedeanProjection_mul_finiteEmbedding_comm B u]
  simp only [mul_assoc]
private theorem smooth_avg {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ρ : Measure S) [IsFiniteMeasure ρ] {b : G1 K n → ℂ}
    (hb : UpperTheory.ConvolutionTheory.C.IsLeftSmooth b) {w : S → ℂ} (hw : Continuous w) {q r : S → archGroup K n} (hq : Continuous q)
    (hr : Continuous r) {y : S → G1 K n} (hy : Continuous y) :
    (isExpLieAlgebra K n).IsSmoothFun fun A : archGroup K n => ∫ s, w s * b (archP K n (q s * A * r s) * y s) ∂ρ := by
  obtain ⟨hsm, U, hU, hinv⟩ := hb
  refine smooth_family (isExpLieAlgebra K n) ρ (f := fun s A => b (archP K n A * y s)) (fun s => hsm (y s)) (fun s₀ => ?_) hw hq hr
  refine ⟨fun s => infPart K n ((y s * (y s₀)⁻¹ : G1 K n) : AdelicGLn.AdelicGL K n),
    continuous_infPart.comp (continuous_subtype_val.comp (hy.mul continuous_const)), ?_⟩
  filter_upwards [hy.continuousAt.preimage_mem_nhds (dec_near (y s₀) U hU)] with s hs A
  obtain ⟨u, hu, e⟩ := hs
  exact (congrArg (fun t => b (archP K n A * t)) e).trans (slide hinv _ _ hu (y s₀))
end Adel
section Gen
private theorem p2mLocal_integ {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {U : Set X} (hU : IsCompact U) {ν : Measure X} [IsFiniteMeasure ν] (hs : ∀ᵐ k ∂ν, k ∈ U) {F : X → ℂ}
    (hF : Continuous F) : Integrable F ν := by
  have h := hF.continuousOn.integrableOn_compact (μ := ν) hU
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at h
private theorem inv_preserved {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (ν : Measure G) [IsProbabilityMeasure ν] (U : Subgroup G) (hs : ∀ᵐ k ∂ν, k ∈ U)
    (hi : ∀ k ∈ U, MeasurePreserving (k * ·) ν ν) : ν.map (·⁻¹) = ν := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ measurable_inv]
  have hm : Measurable fun p : G × G => φ (p.1⁻¹ * p.2) := hφ.comp (measurable_fst.inv.mul measurable_snd)
  have a1 : ∫⁻ k, ∫⁻ x, φ (k⁻¹ * x) ∂ν ∂ν = ∫⁻ x, φ x ∂ν := by
    rw [lintegral_congr_ae (g := fun _ => ∫⁻ x, φ x ∂ν)
      (hs.mono fun k hk => (hi _ (U.inv_mem hk)).lintegral_comp hφ)]
    simp
  have a2 : ∫⁻ x, ∫⁻ k, φ (k⁻¹ * x) ∂ν ∂ν = ∫⁻ k, φ k⁻¹ ∂ν := by
    rw [lintegral_congr_ae (g := fun _ => ∫⁻ k, φ k⁻¹ ∂ν) (hs.mono fun x hx => ?_)]
    · simp
    · have := (hi _ hx).lintegral_comp (f := fun k => φ (k⁻¹ * x)) (hφ.comp (measurable_inv.mul_const x))
      rw [← this]
      simp
  rw [← a1, ← a2]
  exact (lintegral_lintegral_swap hm.aemeasurable).symm
end Gen
section Typ
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (D : TypeDat K n)
private theorem inv_int (φ : G1 K n → ℂ) : ∫ k, φ k⁻¹ ∂D.ν = ∫ k, φ k ∂D.ν := by
  haveI := D.prob
  have h := integral_map_equiv (μ := D.ν) (MeasurableEquiv.inv (G1 K n)) φ
  rw [show Measure.map (MeasurableEquiv.inv (G1 K n)) D.ν = D.ν from inv_preserved D.ν D.U D.supp D.inv] at h
  exact h.symm
private theorem integ₂ {F : G1 K n × G1 K n → ℂ} (hF : Continuous F) : Integrable F (D.ν.prod D.ν) := by
  haveI := D.prob
  have hU := (typeFin D).1
  refine p2mLocal_integ (hU.prod hU) ?_ hF
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae D.supp, Measure.quasiMeasurePreserving_snd.ae D.supp] with z a b
  exact ⟨a, b⟩
private theorem cont_int {Φ : G1 K n → G1 K n → ℂ} (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous fun x => ∫ k, Φ x k ∂D.ν := by
  haveI := D.prob
  have := continuous_parametric_integral_of_continuous (μ := D.ν) hΦ (typeFin D).1
  rwa [Measure.restrict_eq_self_of_ae_mem D.supp] at this
private theorem sub_int (f : G1 K n → ℂ) :
    ∫ k, f k ∂D.ν = ∫ s : (D.U : Set (G1 K n)), f s ∂(Measure.comap Subtype.val D.ν) := by
  rw [integral_subtype_comap (typeFin D).1.isClosed.measurableSet, Measure.restrict_eq_self_of_ae_mem D.supp]
private theorem fin_comap : IsFiniteMeasure (Measure.comap (Subtype.val : ↥(D.U : Set (G1 K n)) → G1 K n) D.ν) := by
  haveI := D.prob
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe (typeFin D).1.isClosed.measurableSet).comap_apply]
  exact measure_lt_top _ _
private theorem idem_int {Φ : G1 K n → ℂ} (hΦ : Continuous Φ) :
    ∫ h, D.e h * ∫ k, D.e k * Φ (h * k) ∂D.ν ∂D.ν = ∫ k, D.e k * Φ k ∂D.ν := by
  haveI := D.prob
  have h1 : ∀ᵐ h ∂D.ν, D.e h * ∫ k, D.e k * Φ (h * k) ∂D.ν = ∫ k, D.e h * (D.e (h⁻¹ * k) * Φ k) ∂D.ν :=
    D.supp.mono fun h hh => by
      have := (D.inv h hh).integral_comp (measurableEmbedding_mulLeft h) (fun k => D.e (h⁻¹ * k) * Φ k)
      rw [integral_const_mul, ← this]
      simp
  rw [integral_congr_ae h1, integral_integral_swap
    (integ₂ D (F := Function.uncurry fun h k => D.e h * (D.e (h⁻¹ * k) * Φ k))
      ((D.cont.comp continuous_fst).mul ((D.cont.comp (continuous_fst.inv.mul continuous_snd)).mul (hΦ.comp continuous_snd))))]
  refine integral_congr_ae (D.supp.mono fun k hk => ?_)
  simp only [← mul_assoc]
  rw [integral_mul_const, D.idem k hk]
end Typ
section Ops
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
private theorem conj_arch (m : G1 K n) (A : archGroup K n) :
    m * archP K n A = archP K n (infPart K n (m : AdelicGLn.AdelicGL K n) * A * (infPart K n (m : AdelicGLn.AdelicGL K n))⁻¹) * m := by
  set κ := infPart K n (m : AdelicGLn.AdelicGL K n) with hκ
  have hA : ∀ a : archGroup K n, (archP K n a : AdelicGLn.AdelicGL K n) =
      infEmb K n a * (centralSection K n (detModule K n (infEmb K n a)))⁻¹ := fun a => by
    rw [← retract_infEmb, coe_retractOne]
  have hd : detModule K n (infEmb K n (κ * A * κ⁻¹)) = detModule K n (infEmb K n A) := by
    simp only [map_mul, map_inv]
    exact mul_inv_cancel_comm _ _
  have hm : (m : AdelicGLn.AdelicGL K n) = infEmb K n κ * finEmb K n (finPart K n (m : AdelicGLn.AdelicGL K n)) :=
    (infEmb_infPart_mul_finEmb_finPart _).symm
  have h1 : (m : AdelicGLn.AdelicGL K n) * infEmb K n A = infEmb K n (κ * A * κ⁻¹) * m := by
    conv_lhs => rw [hm, mul_assoc, ← infEmb_mul_finEmb_comm, ← mul_assoc, ← map_mul]
    conv_rhs => rw [hm, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  ext1
  rw [Subgroup.coe_mul, Subgroup.coe_mul, hA, hA, hd, ← mul_assoc, h1, mul_assoc, ← centralSection_inv_mul_comm, ← mul_assoc]
private theorem fin_conj {m : G1 K n} (hm : (m : AdelicGLn.AdelicGL K n) ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)))
    (u : AdelicGLn.integralFiniteGL K n) :
    ∃ φ : AdelicGLn.integralFiniteGL K n, m * finOne K n u = finOne K n (φ * u * φ⁻¹) * m := by
  obtain ⟨φ, hφ⟩ : ∃ φ : AdelicGLn.integralFiniteGL K n,
      (φ : AdelicGLn.FiniteAdelicGL K n) = finPart K n (m : AdelicGLn.AdelicGL K n) := ⟨⟨_, finPart_mem_integralFiniteGL hm⟩, rfl⟩
  obtain ⟨κ, e⟩ : ∃ κ, (m : AdelicGLn.AdelicGL K n) = infEmb K n κ * finEmb K n (φ : AdelicGLn.FiniteAdelicGL K n) :=
    ⟨_, by rw [hφ, infEmb_infPart_mul_finEmb_finPart]⟩
  refine ⟨φ, ?_⟩
  ext1
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_finOne, coe_finOne, e]
  have hw := infEmb_mul_finEmb_comm κ ((φ * u * φ⁻¹ : AdelicGLn.integralFiniteGL K n) : AdelicGLn.FiniteAdelicGL K n)
  rw [← mul_assoc (finEmb K n _), ← hw, mul_assoc, mul_assoc]
  congr 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  simp
variable (D : TypeDat K n)
private theorem exR (f : CC K n) : ∃ b : CC K n, (∀ g, b g = ∫ k, f (g * k⁻¹) * D.e k ∂D.ν) ∧
    (UpperTheory.ConvolutionTheory.C.IsLeftSmooth f → UpperTheory.ConvolutionTheory.C.IsLeftSmooth b) := by
  have hU := (typeFin D).1
  have hc : Continuous fun g => ∫ k, f (g * k⁻¹) * D.e k ∂D.ν :=
    cont_int D (Φ := fun g k => f (g * k⁻¹) * D.e k)
      ((f.continuous.comp (continuous_fst.mul continuous_snd.inv)).mul (D.cont.comp continuous_snd))
  have hz : ∀ g, g ∉ tsupport f * (D.U : Set (G1 K n)) → ∫ k, f (g * k⁻¹) * D.e k ∂D.ν = 0 := fun g hg => by
    refine integral_eq_zero_of_ae (D.supp.mono fun k hk => ?_)
    have : f (g * k⁻¹) = 0 := by
      by_contra h0
      exact hg ⟨_, subset_tsupport _ h0, k, hk, by simp⟩
    simp [this]
  refine ⟨⟨⟨_, hc⟩, HasCompactSupport.intro (f.hasCompactSupport.isCompact.mul hU) hz⟩, fun _ => rfl, fun hf => ⟨fun x => ?_, ?_⟩⟩
  · haveI : CompactSpace (D.U : Set (G1 K n)) := isCompact_iff_compactSpace.1 hU
    haveI := fin_comap D
    have := smooth_avg (Measure.comap Subtype.val D.ν) hf (w := fun s : (D.U : Set (G1 K n)) => D.e s)
      (D.cont.comp continuous_subtype_val) (q := fun _ => 1) (r := fun _ => 1) continuous_const continuous_const
      (y := fun s => x * (s : G1 K n)⁻¹) (continuous_const.mul continuous_subtype_val.inv)
    convert this using 2 with A
    change ∫ k, f (archP K n A * x * k⁻¹) * D.e k ∂D.ν = _
    rw [sub_int]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp [mul_comm (D.e _), mul_assoc]
  · obtain ⟨-, U, hUo, hinv⟩ := hf
    refine ⟨U, hUo, fun u hu x => ?_⟩
    change ∫ k, f (finOne K n u * x * k⁻¹) * D.e k ∂D.ν = ∫ k, f (x * k⁻¹) * D.e k ∂D.ν
    simp only [mul_assoc, hinv u hu]
private theorem exL (f : CC K n) : ∃ c : CC K n, (∀ g, c g = ∫ k, D.e k * f (k⁻¹ * g) ∂D.ν) ∧
    (UpperTheory.ConvolutionTheory.C.IsLeftSmooth f → UpperTheory.ConvolutionTheory.C.IsLeftSmooth c) := by
  have hU := (typeFin D).1
  have hc : Continuous fun g => ∫ k, D.e k * f (k⁻¹ * g) ∂D.ν :=
    cont_int D (Φ := fun g k => D.e k * f (k⁻¹ * g))
      ((D.cont.comp continuous_snd).mul (f.continuous.comp (continuous_snd.inv.mul continuous_fst)))
  have hz : ∀ g, g ∉ (D.U : Set (G1 K n)) * tsupport f → ∫ k, D.e k * f (k⁻¹ * g) ∂D.ν = 0 := fun g hg => by
    refine integral_eq_zero_of_ae (D.supp.mono fun k hk => ?_)
    have : f (k⁻¹ * g) = 0 := by
      by_contra h0
      exact hg ⟨k, hk, _, subset_tsupport _ h0, by simp⟩
    simp [this]
  refine ⟨⟨⟨_, hc⟩, HasCompactSupport.intro (hU.mul f.hasCompactSupport.isCompact) hz⟩, fun _ => rfl, fun hf => ⟨fun x => ?_, ?_⟩⟩
  · haveI : CompactSpace (D.U : Set (G1 K n)) := isCompact_iff_compactSpace.1 hU
    haveI := fin_comap D
    let κ : ↥(D.U : Set (G1 K n)) → archGroup K n := fun s => infPart K n (((s : G1 K n)⁻¹ : G1 K n) : AdelicGLn.AdelicGL K n)
    have hκ : Continuous κ := continuous_infPart.comp (continuous_subtype_val.comp continuous_subtype_val.inv)
    have := smooth_avg (Measure.comap Subtype.val D.ν) hf (w := fun s : (D.U : Set (G1 K n)) => D.e s)
      (D.cont.comp continuous_subtype_val) (q := κ) (r := fun s => (κ s)⁻¹) hκ hκ.inv (y := fun s => (s : G1 K n)⁻¹ * x)
      (continuous_subtype_val.inv.mul continuous_const)
    convert this using 2 with A
    change ∫ k, D.e k * f (k⁻¹ * (archP K n A * x)) ∂D.ν = _
    rw [sub_int]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [← mul_assoc]
    rw [conj_arch]
  · obtain ⟨-, U, hUo, hinv⟩ := hf
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo U.one_mem
    refine ⟨N.toOpenSubgroup.toSubgroup, N.toOpenSubgroup.isOpen, fun u hu x => ?_⟩
    change ∫ k, D.e k * f (k⁻¹ * (finOne K n u * x)) ∂D.ν = ∫ k, D.e k * f (k⁻¹ * x) ∂D.ν
    refine integral_congr_ae (D.supp.mono fun k hk => ?_)
    have hk' : k⁻¹ ∈ KG K n := SetLike.le_def.1 (typeFin D).2.1 (D.U.inv_mem hk)
    rw [KG, Subgroup.mem_comap] at hk'
    obtain ⟨φ, hφ⟩ := fin_conj (m := k⁻¹) hk' u
    beta_reduce
    rw [← mul_assoc, hφ, mul_assoc, hinv _ (hN (N.isNormal'.conj_mem u hu φ))]
end Ops
end

set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution :
    ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (D : TypeDat K n) (a₀ : CC K n), CuspidalProjection.ccStar a₀ = a₀ → UpperTheory.ConvolutionTheory.C.IsLeftSmooth a₀ →
      ∃ a : CC K n, D.Hecke a ∧ CuspidalProjection.ccStar a = a ∧ UpperTheory.ConvolutionTheory.C.IsLeftSmooth a ∧
        ∀ g, a g = ∫ k, ∫ k', D.e k * a₀ (k⁻¹ * g * k'⁻¹) * D.e k' ∂D.ν ∂D.ν := by
  intro K _ _ n μ _ D a₀ hst hsm
  haveI := D.prob
  obtain ⟨b, hb, hbs⟩ := exR D a₀
  obtain ⟨a, ha, has⟩ := exL D b
  have hform : ∀ g, a g = ∫ k, ∫ k', D.e k * a₀ (k⁻¹ * g * k'⁻¹) * D.e k' ∂D.ν ∂D.ν := fun g => by
    rw [ha]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    beta_reduce
    rw [hb, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k' => ?_)
    simp only [mul_assoc]
  have hs₀ : ∀ y, conj (a₀ y) = a₀ y⁻¹ := fun y => by
    have := DFunLike.congr_fun hst y⁻¹
    rwa [CuspidalProjection.ccStar_apply, inv_inv] at this
  have hTc : Continuous fun p : G1 K n × G1 K n => a₀ (p.1 * p.2) := a₀.continuous.comp (continuous_fst.mul continuous_snd)
  have key : ∀ g, conj (a g⁻¹) = a g := fun g => by
    let T : G1 K n → G1 K n → ℂ := fun k k' => D.e k * a₀ (k⁻¹ * g * k'⁻¹) * D.e k'
    have hT : Continuous (Function.uncurry fun k k' => T k' k) :=
      ((D.cont.comp continuous_snd).mul (a₀.continuous.comp ((continuous_snd.inv.mul continuous_const).mul
        continuous_fst.inv))).mul (D.cont.comp continuous_fst)
    calc conj (a g⁻¹) = ∫ k, ∫ k', T k'⁻¹ k⁻¹ ∂D.ν ∂D.ν := by
          rw [hform, ← integral_conj]
          refine integral_congr_ae (D.supp.mono fun k hk => ?_)
          beta_reduce
          rw [← integral_conj]
          refine integral_congr_ae (D.supp.mono fun k' hk' => ?_)
          simp only [T, map_mul, ← D.star k hk, ← D.star k' hk', hs₀, mul_inv_rev, inv_inv, mul_assoc]
          ring
      _ = ∫ k, ∫ k', T k' k⁻¹ ∂D.ν ∂D.ν :=
          integral_congr_ae (Eventually.of_forall fun k => inv_int D fun k' => T k' k⁻¹)
      _ = ∫ k, ∫ k', T k' k ∂D.ν ∂D.ν := inv_int D fun k => ∫ k', T k' k ∂D.ν
      _ = ∫ k', ∫ k, T k' k ∂D.ν ∂D.ν := integral_integral_swap (integ₂ D hT)
      _ = a g := (hform g).symm
  have hL : ∀ g, ∫ k, D.e k * a (k⁻¹ * g) ∂D.ν = a g := fun g => by
    rw [ha g, ← idem_int D (Φ := fun k => b (k⁻¹ * g)) (b.continuous.comp (continuous_inv.mul continuous_const))]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    beta_reduce
    rw [ha]
    simp only [mul_inv_rev, mul_assoc]
  have hR : ∀ g, ∫ k, a (g * k⁻¹) * D.e k ∂D.ν = a g := fun g => by
    have h2 := inv_int D fun k => D.e k * a (k⁻¹ * g⁻¹)
    simp only [inv_inv] at h2
    rw [hL] at h2
    rw [← key g, ← h2, ← integral_conj]
    refine integral_congr_ae (D.supp.mono fun k hk => ?_)
    simp only [map_mul, D.star k hk, Complex.conj_conj]
    rw [show k * g⁻¹ = (g * k⁻¹)⁻¹ by simp, key, mul_comm]
  refine ⟨a, fun g => ⟨hL g, hR g⟩, ?_, has (hbs hsm), hform⟩
  ext g
  rw [CuspidalProjection.ccStar_apply, key]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
