-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.positionOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:44:20.930594+00:00
-- url     : https://prove2.me/submissions/b4f4ce53-1271-4d78-8f7f-f2fa1b37554a

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_8f.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PositionOf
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
import Theorems.hex_99.hex_27.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_mem_unitaryGroup
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_d1.hex_94.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archCompact_of_unitary
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_bb.hex_50.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_archMatOfComps
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
import Theorems.hex_8b.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeModular
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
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
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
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
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_e9.hex_a6.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_finProj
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
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_Whittaker_coe_pullL
import Theorems.hex_25.hex_cf.Thm_GroundTheory_Automorphic_Whittaker_sigmaRes_apply
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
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
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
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
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
attribute [local simp] GroundTheory.Automorphic.MultiplicityOne.coe_finProj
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
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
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
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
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
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


section
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.ConvolutionTheory Matrix
open scoped ComplexConjugate NumberField.LiesOver
namespace UpperTheory.ConvolutionTheory.L1
section co
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
private theorem co_cases (τ : K →+* ℂ) :
    (∀ a, co τ a = a.2 ⟨mk τ, cpx _⟩) ∨ (∀ a, co τ a = conj (a.2 ⟨mk τ, cpx _⟩)) := by
  by_cases h : (mk τ).embedding = τ
  · left; intro a; simp [co, h]
  · right; intro a; simp [co, h]
private theorem co_along (τ : K →+* ℂ) (z : ℂ) : co τ (along τ z) = z := by
  by_cases h : (mk τ).embedding = τ
  · simp [co, h, along]
  · simp [co, h, along]
private theorem along_mul (τ : K →+* ℂ) (a : mixedSpace K) : along τ 1 * a = along τ (co τ a) := by
  refine Prod.ext ?_ ?_
  · simp [along]
  · funext ⟨w, hw⟩
    by_cases h : w = mk τ
    · subst h
      by_cases h : (mk τ).embedding = τ
      · simp [co, h, along]
      · simp [co, h, along]
    · simp [along, h]
private theorem along_zero (τ : K →+* ℂ) : along τ 0 = 0 := by
  refine Prod.ext rfl ?_
  funext ⟨w, hw⟩
  simp [along]
private theorem ne_zero_co {a : mixedSpace K} (ha : a ≠ 0) : ∃ τ : K →+* ℂ, co τ a ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply ha
  refine Prod.ext ?_ ?_
  · funext ⟨w, hw⟩
    exact absurd hw (not_isReal_iff_isComplex.2 (cpx w))
  · funext ⟨w, hw⟩
    have h := hc w.embedding
    have hm : mk w.embedding = w := mk_embedding w
    rcases co_cases w.embedding with h1 | h1
    · rw [h1] at h
      simpa [hm] using h
    · rw [h1] at h
      simpa [hm] using h
private theorem mk_eq_of_co_along {τ τ₀ : K →+* ℂ} {z : ℂ} (h : co τ (along τ₀ z) ≠ 0) : mk τ = mk τ₀ := by
  by_contra hc
  apply h
  rcases co_cases τ with h1 | h1 <;> simp [h1, along, hc]
private theorem continuous_cc (w : InfinitePlace K) (τ : K →+* ℂ) : Continuous (cc w τ) := by
  have h0 : Continuous (Completion.extensionEmbedding w) := (Completion.isometry_extensionEmbedding w).continuous
  by_cases h : w.embedding = τ
  · simpa [cc, h] using h0
  · simpa [cc, h] using Complex.continuous_conj.comp h0
private theorem cc_alg (τ : K →+* ℂ) (w : InfinitePlace K) (h : mk τ = w) (x : K) :
    cc w τ (algebraMap K w.Completion x) = τ x := by
  subst h
  have e : Completion.extensionEmbedding (mk τ) (algebraMap K _ x) = (mk τ).embedding x := by
    rw [Completion.algebraMap_apply]
    exact Completion.extensionEmbedding_coe _ _
  by_cases h1 : (mk τ).embedding = τ
  · rw [cc, if_pos h1, e, h1]
  · have h := (embedding_mk_eq τ).resolve_left h1
    rw [cc, if_neg h1, RingHom.comp_apply, e, h]
    simp [ComplexEmbedding.conjugate_coe_eq]
private theorem co_psi (τ : K →+* ℂ) (y : InfiniteAdeleRing K) :
    co τ (InfiniteAdeleRing.ringEquiv_mixedSpace K y) = cc (mk τ) τ (y (mk τ)) := by
  by_cases h : (mk τ).embedding = τ
  · simp [co, cc, h, InfiniteAdeleRing.ringEquiv_mixedSpace_apply, complexComp]
  · simp [co, cc, h, InfiniteAdeleRing.ringEquiv_mixedSpace_apply, complexComp]
private theorem cc_unique (w : InfinitePlace K) (f g : w.Completion →+* ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g := by
  have hd : DenseRange (algebraMap K w.Completion) := by
    refine Dense.mono ?_ (Completion.denseRange_coe w)
    rintro _ ⟨x, rfl⟩
    exact ⟨WithAbs.equiv _ x, Completion.algebraMap_apply _ _⟩
  exact DFunLike.coe_injective (hd.equalizer hf hg (funext h))
private theorem conj_unitary {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : M ∈ unitaryGroup (Fin n) ℂ) :
    M.map (starRingEnd ℂ) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff] at h ⊢
  have h2 := congrArg (RingHom.mapMatrix (starRingEnd ℂ)) h
  rw [map_mul, map_one] at h2
  have e : star (M.map (starRingEnd ℂ)) = RingHom.mapMatrix (starRingEnd ℂ) (star M) := by
    ext i j
    simp [Matrix.star_apply]
  rw [e]
  exact h2
private theorem co_unitary {n : ℕ} (τ : K →+* ℂ) (M : Matrix (Fin n) (Fin n) (mixedSpace K)) :
    M.map (co τ) ∈ unitaryGroup (Fin n) ℂ ↔ M.map (complexComp ⟨mk τ, cpx _⟩) ∈ unitaryGroup (Fin n) ℂ := by
  rcases co_cases τ with h1 | h1
  · have e : M.map (co τ) = M.map (complexComp ⟨mk τ, cpx _⟩) := by ext i j; simp [h1]
    rw [e]
  · have e : M.map (co τ) = (M.map (complexComp ⟨mk τ, cpx _⟩)).map (starRingEnd ℂ) := by ext i j; simp [h1]
    have e2 : M.map (complexComp ⟨mk τ, cpx _⟩) = (M.map (co τ)).map (starRingEnd ℂ) := by ext i j; simp [h1]
    exact ⟨fun h => e2 ▸ conj_unitary h, fun h => e ▸ conj_unitary h⟩
private theorem co_unitary_of_mk {n : ℕ} {τ τ₀ : K →+* ℂ} (h : mk τ = mk τ₀) (M : Matrix (Fin n) (Fin n) (mixedSpace K)) :
    M.map (co τ) ∈ unitaryGroup (Fin n) ℂ ↔ M.map (co τ₀) ∈ unitaryGroup (Fin n) ℂ := by
  have e : (⟨mk τ, cpx _⟩ : {w : InfinitePlace K // IsComplex w}) = ⟨mk τ₀, cpx _⟩ := Subtype.ext h
  rw [co_unitary, co_unitary, e]
private theorem archC_iff {n : ℕ} (x : archGroup K n) :
    x ∈ archCompact K n ↔
      ∀ τ : K →+* ℂ, (mat ((x : (ArchMatrix K n)ˣ) : ArchMatrix K n)).map (co τ) ∈ unitaryGroup (Fin n) ℂ := by
  constructor
  · intro hx τ
    rw [co_unitary]
    exact complexCompM_mem_unitaryGroup hx ⟨mk τ, cpx _⟩
  · intro h
    refine mem_archCompact_of_unitary x (fun v => absurd v.2 (not_isReal_iff_isComplex.2 (cpx _))) fun v => ?_
    have h1 := (co_unitary _ _).1 (h v.1.embedding)
    have e : (⟨mk v.1.embedding, cpx _⟩ : {w : InfinitePlace K // IsComplex w}) = v := Subtype.ext (mk_embedding _)
    rw [e] at h1
    exact h1
end co
section ext
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F]
private theorem totC (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F] :
    IsTotallyComplex E := ⟨fun w => by
  rw [← not_isReal_iff_isComplex]
  intro h
  have h1 := isReal_iff.1 h
  have h2 := ComplexEmbedding.IsReal.comp (algebraMap F E) h1
  exact not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (mk (w.embedding.comp (algebraMap F E))))
    (isReal_mk_iff.2 h2)⟩
variable [IsTotallyComplex E]
private theorem co_iota (τ : E →+* ℂ) (y : InfiniteAdeleRing F) :
    co τ (InfiniteAdeleRing.ringEquiv_mixedSpace E (GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap (K := F) (L := E) y)) =
      co (τ.comp (algebraMap F E)) (InfiniteAdeleRing.ringEquiv_mixedSpace F y) := by
  rw [co_psi, co_psi]
  have key : ∀ (v : InfinitePlace F), mk (τ.comp (algebraMap F E)) = v →
      cc (mk (τ.comp (algebraMap F E))) (τ.comp (algebraMap F E)) (y (mk (τ.comp (algebraMap F E)))) =
        cc v (τ.comp (algebraMap F E)) (y v) := by
    rintro _ rfl
    rfl
  have hv : mk (τ.comp (algebraMap F E)) = (mk τ).comap (algebraMap F E) := (comap_mk _ _).symm
  rw [key _ hv, GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply]
  have hcont : Continuous (algebraMap ((mk τ).comap (algebraMap F E)).Completion (mk τ).Completion) :=
    NumberField.LiesOver.continuous_completionMap (v := (mk τ).comap (algebraMap F E)) (w := mk τ)
  have h : (cc (mk τ) τ).comp (algebraMap ((mk τ).comap (algebraMap F E)).Completion (mk τ).Completion) =
      cc ((mk τ).comap (algebraMap F E)) (τ.comp (algebraMap F E)) := by
    refine cc_unique _ _ _ ((continuous_cc _ _).comp hcont) (continuous_cc _ _) fun x => ?_
    rw [cc_alg _ _ hv, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply F E, cc_alg _ _ rfl]
    rfl
  exact congrArg (fun f => f (y ((mk τ).comap (algebraMap F E)))) h
end ext
section intersection_update_fsHerm_neg_one
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
private theorem cq_apply (τ : K →+* ℂ) (x : InfiniteAdeleRing K) :
    cq τ x = co τ (InfiniteAdeleRing.ringEquiv_mixedSpace K x) := rfl
private theorem cq_P (τ : K →+* ℂ) (z : ℂ) : cq τ (P τ z) = z := by
  rw [cq_apply, P, RingEquiv.apply_symm_apply, co_along]
private theorem twoPow_mul_twoPow (τ : K →+* ℂ) (x : InfiniteAdeleRing K) : P τ 1 * x = P τ (cq τ x) := by
  apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
  rw [map_mul, P, P, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, along_mul, cq_apply]
private theorem P_zero (τ : K →+* ℂ) : P τ 0 = 0 := by
  rw [P, along_zero, map_zero]
private theorem P_one_ne (τ : K →+* ℂ) : P τ 1 ≠ 0 := by
  intro h
  have := cq_P τ 1
  rw [h, map_zero] at this
  exact zero_ne_one this
private theorem idem_eq (τ : K →+* ℂ) {x : InfiniteAdeleRing K} (hx : P τ 1 * x = x) (hi : x * x = x) (h0 : x ≠ 0) :
    x = P τ 1 := by
  have hc : cq τ x * cq τ x = cq τ x := by rw [← map_mul, hi]
  have e : x = P τ (cq τ x) := by rw [← twoPow_mul_twoPow, hx]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h | h
  · rw [h, P_zero] at e
    exact absurd e h0
  · rwa [h] at e
end intersection_update_fsHerm_neg_one
section main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F]
  [IsTotallyComplex E] {σ : E ≃ₐ[F] E} {m : ℕ}
private theorem cq_iota (τ : E →+* ℂ) (y : InfiniteAdeleRing F) :
    cq τ (GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap (K := F) (L := E) y) = cq (τ.comp (algebraMap F E)) y :=
  co_iota τ y
private theorem exists_continuousLinearMap_tens_update (D : InfD σ m) (τ : E →+* ℂ) :
    ∃ k : Fin (m + 1), D.e (P τ 1) = Pi.single k (P (τ.comp (algebraMap F E)) 1) := by
  set τ' := τ.comp (algebraMap F E) with hτ'
  set π : InfiniteAdeleRing E := P τ 1 with hπ
  set πF : InfiniteAdeleRing F := P τ' 1 with hπF
  have hidem : π * π = π := by rw [hπ, twoPow_mul_twoPow, cq_P]
  have hidemF : πF * πF = πF := by rw [hπF, twoPow_mul_twoPow, cq_P]
  have h1 : π * GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap (K := F) (L := E) πF = π := by
    rw [hπ, twoPow_mul_twoPow, cq_iota, ← hτ', hπF, cq_P]
  have h2 : ∀ i, πF * D.e π i = D.e π i := by
    intro i
    have h := congrFun (congrArg D.e h1) i
    rw [map_mul, Pi.mul_apply, D.map_diag, mul_comm] at h
    exact h
  have hne : D.e π ≠ 0 := fun h => P_one_ne τ (D.e.injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hidemk : D.e π k * D.e π k = D.e π k := by
    have h := congrFun (congrArg D.e hidem) k
    rwa [map_mul, Pi.mul_apply] at h
  have hk1 : D.e π k = πF := idem_eq τ' (h2 k) hidemk hk
  refine ⟨k, ?_⟩
  have hs : D.e.symm (Pi.single k πF) = π := by
    refine idem_eq τ ?_ ?_ ?_
    · apply D.e.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      funext j
      by_cases hj : j = k
      · subst hj
        have hk1' : D.e (P τ 1) j = πF := hk1
        simp [hk1', hidemF]
      · simp [Pi.single_eq_of_ne hj]
    · apply D.e.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      funext j
      by_cases hj : j = k
      · subst hj
        simp [hidemF]
      · simp [Pi.single_eq_of_ne hj]
    · intro h
      have h' := congrArg D.e h
      rw [RingEquiv.apply_symm_apply, map_zero] at h'
      have := congrFun h' k
      simp only [Pi.single_eq_same, Pi.zero_apply] at this
      exact P_one_ne τ' this
  rw [← hs, RingEquiv.apply_symm_apply]
private theorem position_P (D : InfD σ m) (τ : E →+* ℂ) (k : Fin (m + 1))
    (hk : D.e (P τ 1) = Pi.single k (P (τ.comp (algebraMap F E)) 1)) (z : ℂ) :
    D.e (P τ z) = Pi.single k (P (τ.comp (algebraMap F E)) z) := by
  have h : P τ z = P τ 1 * GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap (K := F) (L := E) (P (τ.comp (algebraMap F E)) z) := by
    rw [twoPow_mul_twoPow, cq_iota, cq_P]
  rw [h, map_mul, hk]
  funext j
  by_cases hj : j = k
  · subst hj
    rw [Pi.mul_apply, D.map_diag, Pi.single_eq_same, Pi.single_eq_same, twoPow_mul_twoPow, cq_P]
  · simp [Pi.single_eq_of_ne hj]
private theorem position_cq (D : InfD σ m) (τ : E →+* ℂ) (k : Fin (m + 1))
    (hk : D.e (P τ 1) = Pi.single k (P (τ.comp (algebraMap F E)) 1)) (x : InfiniteAdeleRing E) :
    cq (τ.comp (algebraMap F E)) (D.e x k) = cq τ x := by
  have h := congrFun (congrArg D.e (twoPow_mul_twoPow τ x)) k
  rw [map_mul, Pi.mul_apply, hk, position_P D τ k hk (cq τ x), Pi.single_eq_same, Pi.single_eq_same, twoPow_mul_twoPow] at h
  have h' := congrArg (cq (τ.comp (algebraMap F E))) h
  rwa [cq_P, cq_P] at h'
private theorem exists_over (D : InfD σ m) (i : Fin (m + 1)) (τ₀ : F →+* ℂ) :
    ∃ τ : E →+* ℂ, D.e (P τ 1) = Pi.single i (P (τ.comp (algebraMap F E)) 1) ∧ mk (τ.comp (algebraMap F E)) = mk τ₀ := by
  set e : InfiniteAdeleRing E := D.e.symm (Pi.single i (P τ₀ 1)) with he
  have hDe : D.e e = Pi.single i (P τ₀ 1) := RingEquiv.apply_symm_apply _ _
  have hne : InfiniteAdeleRing.ringEquiv_mixedSpace E e ≠ 0 := by
    intro h
    have h0 : e = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace E).injective (h.trans (map_zero _).symm)
    rw [h0, map_zero] at hDe
    have := congrFun hDe i
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact P_one_ne τ₀ this.symm
  obtain ⟨τ, hτ⟩ := ne_zero_co hne
  obtain ⟨k, hk⟩ := exists_continuousLinearMap_tens_update D τ
  have h1 := position_cq D τ k hk e
  rw [hDe] at h1
  by_cases hki : k = i
  · subst hki
    refine ⟨τ, hk, ?_⟩
    rw [Pi.single_eq_same] at h1
    refine mk_eq_of_co_along (z := 1) ?_
    have h2 : co (τ.comp (algebraMap F E)) (along τ₀ 1) = cq (τ.comp (algebraMap F E)) (P τ₀ 1) := by
      rw [cq_apply, P, RingEquiv.apply_symm_apply]
    rw [h2, h1]
    exact hτ
  · rw [Pi.single_eq_of_ne hki, map_zero] at h1
    exact absurd h1.symm hτ
end main
end UpperTheory.ConvolutionTheory.L1
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.ConvolutionTheory Matrix
open scoped ComplexConjugate NumberField.LiesOver
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
namespace UpperTheory.ConvolutionTheory.L1
namespace _root_.UpperTheory.ConvolutionTheory.L1
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.L1.PositionOf := by
  intro F E _ _ _ _ _ _ σ m D
  haveI : IsTotallyComplex E := totC F E
  have entry : ∀ (n : ℕ) (g : archGroup E n) (i : Fin (m + 1)) (τ : E →+* ℂ),
      D.e (P τ 1) = Pi.single i (P (τ.comp (algebraMap F E)) 1) →
      (mat (((compA D n i g : archGroup F n) : (ArchMatrix F n)ˣ) : ArchMatrix F n)).map (co (τ.comp (algebraMap F E))) =
        (mat ((g : (ArchMatrix E n)ˣ) : ArchMatrix E n)).map (co τ) := by
    intro n g i τ hk
    ext a b
    have h := position_cq D τ i hk ((InfiniteAdeleRing.ringEquiv_mixedSpace E).symm (mat ((g : (ArchMatrix E n)ˣ) : ArchMatrix E n) a b))
    rw [cq_apply, cq_apply, RingEquiv.apply_symm_apply] at h
    exact h
  refine ⟨fun τ => ?_, fun n g => ?_⟩
  · obtain ⟨k, hk⟩ := exists_continuousLinearMap_tens_update D τ
    refine ⟨k, fun z => ?_⟩
    have h := position_P D τ k hk z
    exact (D.e.symm_apply_apply (P τ z)).symm.trans (congrArg D.e.symm h)
  · rw [archC_iff]
    constructor
    · intro h i
      rw [archC_iff]
      intro τ₀
      obtain ⟨τ, hτ, hm⟩ := exists_over D i τ₀
      rw [← co_unitary_of_mk hm, entry n g i τ hτ]
      exact h τ
    · intro h τ
      obtain ⟨k, hk⟩ := exists_continuousLinearMap_tens_update D τ
      have h1 := (archC_iff _).1 (h k) (τ.comp (algebraMap F E))
      rwa [entry n g k τ hk] at h1
end _root_.UpperTheory.ConvolutionTheory.L1
end UpperTheory.ConvolutionTheory.L1
