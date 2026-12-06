-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.globalZeta_entire_functionalEquation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:55:07.577505+00:00
-- url     : https://prove2.me/submissions/f33ee7e6-863c-41cf-9f72-b57d590b7a48

import Mathlib
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
import Definitions.hex_0a.hex_05.Def_GroundTheory_AutomorphicForms_GL2_GJGlobal
import Theorems.hex_80.hex_ad.Thm_GroundTheory_Automorphic_GJGlobal_continuousOn_dite
import Theorems.hex_9b.hex_26.Thm_GroundTheory_Automorphic_GJGlobal_mellinConvergent_of_bound
import Theorems.hex_48.hex_13.Thm_GroundTheory_Automorphic_GJGlobal_continuous_tsum_inv
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_45.hex_5e.Thm_GroundTheory_Automorphic_GJGlobal_coe_mul_diagonal_mul
import Theorems.hex_9a.hex_42.Thm_GroundTheory_Automorphic_GJGlobal_coe_ratEquiv
import Theorems.hex_5a.hex_31.Thm_GroundTheory_Automorphic_GJGlobal_continuous_of_mem_matrixSchwartzBruhat
import Theorems.hex_d4.hex_3c.Thm_GroundTheory_Automorphic_GJGlobal_continuous_thetaPairing
import Theorems.hex_42.hex_d1.Thm_GroundTheory_Automorphic_GJGlobal_continuous_tsum_GL
import Theorems.hex_db.hex_0c.Thm_GroundTheory_Automorphic_GJGlobal_detPow_inv
import Theorems.hex_8f.hex_31.Thm_GroundTheory_Automorphic_GJGlobal_exists_bound_GL
import Theorems.hex_08.hex_96.Thm_GroundTheory_Automorphic_GJGlobal_exists_bound_GL_inv
import Theorems.hex_68.hex_b7.Thm_GroundTheory_Automorphic_GJGlobal_exists_bound_tsum
import Theorems.hex_56.hex_13.Thm_GroundTheory_Automorphic_GJGlobal_exists_entire_of_symm
import Theorems.hex_13.hex_53.Thm_GroundTheory_Automorphic_GJGlobal_exists_integral_eq_mellin_thetaPairing
import Theorems.hex_49.hex_e8.Thm_GroundTheory_Automorphic_GJGlobal_integrableOn_rpow_mul_ite
import Theorems.hex_7e.hex_85.Thm_GroundTheory_Automorphic_GJGlobal_integral_comp_inv
import Theorems.hex_55.hex_9f.Thm_GroundTheory_Automorphic_GJGlobal_isInvInvariant_haar
import Theorems.hex_12.hex_04.Thm_GroundTheory_Automorphic_GJGlobal_norm_thetaPairing_le
import Theorems.hex_3d.hex_88.Thm_GroundTheory_Automorphic_GJGlobal_thetaPairing_eq
import Theorems.hex_6c.hex_57.Thm_GroundTheory_Automorphic_GJGlobal_tsum_norm_GL_le
import Theorems.hex_e0.hex_6e.Thm_GroundTheory_Automorphic_GJGlobal_tsum_norm_inv_eq
import Theorems.hex_a9.hex_ff.Thm_GroundTheory_Automorphic_GJMatrix_adelicMatrixFourier_mem
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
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
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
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
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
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
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GJGlobal.coe_ratEquiv
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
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
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate Asymptotics
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
set_option maxHeartbeats 1600000
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (hn : 2 ≤ n) (μ : Measure (normOneGL K n))
    [μ.IsHaarMeasure] (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    {φ₁ φ₂ : AdelicGLn.AdelicGL K n → ℂ} (h₁ : φ₁ ∈ cuspForms K n) (h₂ : φ₂ ∈ cuspForms K n)
    (hA : ∀ (s : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
      φ₁ (centralSection K n s * x) = φ₁ x)
    {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} (hΦ : Φ ∈ matrixSchwartzBruhat K n) :
    ∃ σ₀ : ℝ, ∃ Λ Λ' : ℂ → ℂ, Differentiable ℂ Λ ∧ Differentiable ℂ Λ' ∧
      (∀ s : ℂ, σ₀ < s.re → Integrable (zetaIntegrand Φ (matrixCoeff μ φ₁ φ₂) s) ν ∧
        globalZeta ν Φ (matrixCoeff μ φ₁ φ₂) s = Λ s) ∧
      (∀ s : ℂ, σ₀ < s.re → Integrable (zetaIntegrand (adelicMatrixFourier K Φ)
          (fun g => matrixCoeff μ φ₁ φ₂ g⁻¹) s) ν ∧
        globalZeta ν (adelicMatrixFourier K Φ) (fun g => matrixCoeff μ φ₁ φ₂ g⁻¹) s = Λ' s) ∧
      ∀ s : ℂ, Λ s = Λ' (1 - s) := by
  have hn0 : 0 < n := by omega
  have hΦh := adelicMatrixFourier_mem hΦ
  have hΦc : Continuous Φ := continuous_of_mem_matrixSchwartzBruhat hΦ
  have hΦhc : Continuous (adelicMatrixFourier K Φ) := continuous_of_mem_matrixSchwartzBruhat hΦh
  have h₁c : Continuous φ₁ := h₁.1.continuous
  have h₂c : Continuous φ₂ := h₂.1.continuous
  set V : ℝ := (μ (fundamentalDomain (rationalGLOne K n))).toReal ^ 2 with hV

  set Ξ₁ : AdelicGLn.AdelicGL K n → ℂ := fun g => Φ (g : Matrix (Fin n) (Fin n) 𝔸[K]) with hΞ₁
  set Ξ₂ : AdelicGLn.AdelicGL K n → ℂ := fun g => adelicMatrixFourier K Φ
    ((g⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) with hΞ₂
  have hΞ₁c : Continuous Ξ₁ := hΦc.comp Units.continuous_val
  have hΞ₂c : Continuous Ξ₂ := hΦhc.comp (Units.continuous_val.comp continuous_inv)
  set J₁ : ℝ → ℂ := fun t => if h : 0 < t then thetaPairing μ φ₁ φ₂ Ξ₁ ⟨t, h⟩ else 0 with hJ₁
  set J₂ : ℝ → ℂ := fun t => if h : 0 < t then thetaPairing μ φ₁ φ₂ Ξ₂ ⟨t, h⟩ else 0 with hJ₂
  set J' : ℝ → ℂ := fun u => J₂ u⁻¹ with hJ'

  obtain ⟨C₁, M₁, -, hC₁⟩ := exists_bound_tsum hΦ h₁ h₂
  obtain ⟨C₂, M₂, -, hC₂⟩ := exists_bound_tsum hΦh h₂ h₁
  obtain ⟨_, _, _, hsum₂⟩ := exists_bound_GL_inv hn0 hΦ h₁ h₂ 0
  have hB₁ : ∀ (t : {r : ℝ // 0 < r}) (x y : normOneGL K n),
      ‖φ₂ (x : AdelicGLn.AdelicGL K n)‖ * ‖φ₁ (y : AdelicGLn.AdelicGL K n)‖ *
        ‖∑' γ : GL (Fin n) K, Ξ₁ (centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
          AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n))‖ ≤
        C₁ * (max 1 (t : ℝ)⁻¹) ^ M₁ := by
    intro t x y
    obtain ⟨hs, hb⟩ := hC₁ x x.2 y y.2 t
    have hGL := tsum_norm_GL_le _ _ hs
    refine le_trans ?_ hb
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simp only [hΞ₁, coe_mul_diagonal_mul]
    exact (norm_tsum_le_tsum_norm hGL.1).trans hGL.2
  have hB₂ : ∀ (t : {r : ℝ // 0 < r}) (x y : normOneGL K n),
      ‖φ₂ (x : AdelicGLn.AdelicGL K n)‖ * ‖φ₁ (y : AdelicGLn.AdelicGL K n)‖ *
        ‖∑' γ : GL (Fin n) K, Ξ₂ (centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
          AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n))‖ ≤
        C₂ * (max 1 (t : ℝ)) ^ M₂ := by
    intro t x y
    obtain ⟨hs, hb⟩ := hC₂ y y.2 x x.2 t⁻¹
    have hGL := tsum_norm_GL_le _ _ hs
    have hsm := (hsum₂ t x y).1
    rw [mul_comm ‖φ₂ _‖]
    have e : ((t⁻¹ : {r : ℝ // 0 < r}) : ℝ)⁻¹ = (t : ℝ) := inv_inv (t : ℝ)
    rw [e] at hb
    refine le_trans ?_ hb
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (norm_tsum_le_tsum_norm hsm).trans ?_
    rw [tsum_norm_inv_eq]
    exact hGL.2
  have hB₁c : Continuous fun t : {r : ℝ // 0 < r} => C₁ * (max 1 (t : ℝ)⁻¹) ^ M₁ :=
    continuous_const.mul ((continuous_const.max (continuous_subtype_val.inv₀ fun t => t.2.ne')).rpow_const
      fun t => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))))
  have hB₂c : Continuous fun t : {r : ℝ // 0 < r} => C₂ * (max 1 (t : ℝ)) ^ M₂ :=
    continuous_const.mul ((continuous_const.max continuous_subtype_val).rpow_const
      fun t => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))))
  have hTP₁c : Continuous (thetaPairing μ φ₁ φ₂ Ξ₁) :=
    continuous_thetaPairing μ h₁c h₂c (continuous_tsum_GL hΦ) hB₁c hB₁
  have hTP₂c : Continuous (thetaPairing μ φ₁ φ₂ Ξ₂) :=
    continuous_thetaPairing μ h₁c h₂c (continuous_tsum_inv hΦh) hB₂c hB₂
  have hJ₁c : ContinuousOn J₁ (Ioi 0) := continuousOn_dite hTP₁c
  have hJ₂c : ContinuousOn J₂ (Ioi 0) := continuousOn_dite hTP₂c
  have hJ'c : ContinuousOn J' (Ioi 0) :=
    hJ₂c.comp (continuousOn_inv₀.mono fun t (ht : 0 < t) => ht.ne') fun t (ht : 0 < t) =>
      (show (0 : ℝ) < t⁻¹ from inv_pos.2 ht)

  have hsym : ∀ t : ℝ, 0 < t → J₁ t = (t : ℂ) ^ (-((n : ℝ) : ℂ)) * J' t⁻¹ := by
    intro t ht
    have hti : (0 : ℝ) < t⁻¹⁻¹ := by rw [inv_inv]; exact ht
    simp only [hJ₁, hJ', hJ₂, dif_pos ht, dif_pos hti]
    have e : (⟨t⁻¹⁻¹, hti⟩ : {r : ℝ // 0 < r}) = ⟨t, ht⟩ := Subtype.ext (inv_inv t)
    rw [e, thetaPairing_eq μ hn h₁ h₂ hΦ ⟨t, ht⟩]
    congr 1
    rw [Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast]
    push_cast
    rfl

  have hdec₁ : ∀ a : ℝ, J₁ =O[atTop] (· ^ (-a)) := by
    intro a
    obtain ⟨C, M, D, hb⟩ := exists_bound_GL hn0 hΦ h₁ h₂ a
    refine IsBigO.of_bound (V * D) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    simp only [hJ₁, dif_pos ht0]
    have h := norm_thetaPairing_le μ (Ξ := Ξ₁) (φ₁ := φ₁) (φ₂ := φ₂) ⟨t, ht0⟩
      (b := D * t ^ (-a)) fun x y => by
        have := hb ⟨t, ht0⟩ x y
        rw [if_neg (not_lt.2 ht)] at this
        exact this
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    calc _ ≤ V * (D * t ^ (-a)) := h
      _ = V * D * t ^ (-a) := by ring
  have hdec' : ∀ a : ℝ, J' =O[atTop] (· ^ (-a)) := by
    intro a
    obtain ⟨C, M, D, hb⟩ := exists_bound_GL_inv hn0 hΦ h₁ h₂ a
    refine IsBigO.of_bound (V * D) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := lt_trans one_pos hu
    have hi0 : 0 < u⁻¹ := inv_pos.2 hu0
    have hi1 : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    simp only [hJ', hJ₂, dif_pos hi0]
    have h := norm_thetaPairing_le μ (Ξ := Ξ₂) (φ₁ := φ₁) (φ₂ := φ₂) ⟨u⁻¹, hi0⟩
      (b := D * (u⁻¹) ^ a) fun x y => by
        have := hb ⟨u⁻¹, hi0⟩ x y
        rw [if_pos hi1] at this
        exact this
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    calc _ ≤ V * (D * (u⁻¹) ^ a) := h
      _ = V * D * u ^ (-a) := by rw [Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]; ring
  obtain ⟨Λw, Λw', hΛ, hΛ', hΛeq, hΛ'eq, hfe⟩ :=
    exists_entire_of_symm (κ := (n : ℝ)) hJ₁c hJ'c hsym hdec₁ hdec'

  obtain ⟨c, -, hK⟩ := exists_integral_eq_mellin_thetaPairing μ hn0 ν
  obtain ⟨C₁', M₁', D₀, hb₁₀⟩ := exists_bound_GL hn0 hΦ h₁ h₂ 0
  obtain ⟨C₂', M₂', D₀', hb₂₀⟩ := exists_bound_GL_inv hn0 hΦ h₁ h₂ 0
  set w₀ : ℂ := ((n : ℂ) - 1) / 2 with hw₀
  refine ⟨max (max M₁' 0) (max M₂' 0) - ((n : ℝ) - 1) / 2,
    fun s => (c : ℂ) * Λw (s + w₀), fun s => (c : ℂ) * Λw' (s + w₀),
    (hΛ.comp (differentiable_id.add_const _)).const_mul _,
    (hΛ'.comp (differentiable_id.add_const _)).const_mul _, ?_, ?_, ?_⟩
  ·
    intro s hs
    set σ : ℝ := (s + w₀).re with hσ
    have hσre : σ = s.re + ((n : ℝ) - 1) / 2 := by
      rw [hσ, Complex.add_re, hw₀]
      simp
    have hσM : max M₁' 0 < σ := by
      have := le_max_left (max M₁' 0) (max M₂' 0)
      linarith
    obtain ⟨C, M, D, hb⟩ := exists_bound_GL hn0 hΦ h₁ h₂ (σ + 1)
    set B : ℝ → ℝ := fun t => if t < 1 then C₁' * t ^ (-max M₁' 0) else D * t ^ (-(σ + 1))
      with hBdef
    have hbB : ∀ (t : {r : ℝ // 0 < r}) (x y : normOneGL K n),
        Summable (fun γ : GL (Fin n) K => ‖Ξ₁ (centralSection K n t *
          (x : AdelicGLn.AdelicGL K n)⁻¹ * AdelicGLn.diagonal K n γ *
            (y : AdelicGLn.AdelicGL K n))‖) ∧
        ‖φ₂ (x : AdelicGLn.AdelicGL K n)‖ * ‖φ₁ (y : AdelicGLn.AdelicGL K n)‖ *
          ∑' γ : GL (Fin n) K, ‖Ξ₁ (centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
            AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n))‖ ≤ B t := by
      intro t x y
      refine ⟨(hb t x y).1, ?_⟩
      by_cases ht : (t : ℝ) < 1
      · have := (hb₁₀ t x y).2
        rw [if_pos ht] at this
        simp only [hBdef, if_pos ht]
        exact this
      · have := (hb t x y).2
        rw [if_neg ht] at this
        simp only [hBdef, if_neg ht]
        exact this
    have hint : IntegrableOn (fun t : ℝ => t ^ ((s + w₀).re - 1) * B t) (Ioi 0) :=
      integrableOn_rpow_mul_ite (by linarith) (by linarith)
    obtain ⟨hI, hEq⟩ := hK φ₁ φ₂ Ξ₁ (s + w₀) B h₁c h₂c hΞ₁c h₁.1.isLeftInvariant hA
      (fun t x y hx hy => hbB t ⟨x, hx⟩ ⟨y, hy⟩) hint
    refine ⟨hI, ?_⟩
    have hconv : MellinConvergent J₁ (s + w₀) := by
      refine mellinConvergent_of_bound hJ₁c (V := V) (fun t ht => ?_) hint
      simp only [hJ₁, dif_pos ht]
      exact norm_thetaPairing_le μ ⟨t, ht⟩ fun x y => hbB ⟨t, ht⟩ x y
    show ∫ g, Ξ₁ g * matrixCoeff μ φ₁ φ₂ g * detPow g (s + w₀) ∂ν = (c : ℂ) * Λw (s + w₀)
    rw [hEq]
    show (c : ℂ) * mellin J₁ (s + w₀) = (c : ℂ) * Λw (s + w₀)
    rw [hΛeq _ hconv]
  ·
    intro s hs
    set σ : ℝ := (s + w₀).re with hσ
    have hσre : σ = s.re + ((n : ℝ) - 1) / 2 := by
      rw [hσ, Complex.add_re, hw₀]
      simp
    have hσM : max M₂' 0 < σ := by
      have := le_max_right (max M₁' 0) (max M₂' 0)
      linarith
    obtain ⟨C, M, D, hb⟩ := exists_bound_GL_inv hn0 hΦ h₁ h₂ (σ + 1)
    set B : ℝ → ℝ := fun t => if t < 1 then D * t ^ (σ + 1) else C₂' * t ^ max M₂' 0
      with hBdef
    have hbB : ∀ (t : {r : ℝ // 0 < r}) (x y : normOneGL K n),
        Summable (fun γ : GL (Fin n) K => ‖Ξ₂ (centralSection K n t *
          (x : AdelicGLn.AdelicGL K n)⁻¹ * AdelicGLn.diagonal K n γ *
            (y : AdelicGLn.AdelicGL K n))‖) ∧
        ‖φ₂ (x : AdelicGLn.AdelicGL K n)‖ * ‖φ₁ (y : AdelicGLn.AdelicGL K n)‖ *
          ∑' γ : GL (Fin n) K, ‖Ξ₂ (centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
            AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n))‖ ≤ B t := by
      intro t x y
      refine ⟨(hb t x y).1, ?_⟩
      by_cases ht : (t : ℝ) < 1
      · have := (hb t x y).2
        rw [if_pos ht] at this
        simp only [hBdef, if_pos ht]
        exact this
      · have := (hb₂₀ t x y).2
        rw [if_neg ht] at this
        simp only [hBdef, if_neg ht]
        exact this
    have hint : IntegrableOn (fun t : ℝ => t ^ ((-(s + w₀)).re - 1) * B t) (Ioi 0) := by
      rw [Complex.neg_re]
      exact integrableOn_rpow_mul_ite (by linarith) (by linarith)
    obtain ⟨hI, hEq⟩ := hK φ₁ φ₂ Ξ₂ (-(s + w₀)) B h₁c h₂c hΞ₂c h₁.1.isLeftInvariant hA
      (fun t x y hx hy => hbB t ⟨x, hx⟩ ⟨y, hy⟩) hint
    have := isInvInvariant_haar ν hn0
    have hfun : zetaIntegrand (adelicMatrixFourier K Φ) (fun g => matrixCoeff μ φ₁ φ₂ g⁻¹) s =
        fun g => (fun h => Ξ₂ h * matrixCoeff μ φ₁ φ₂ h * detPow h (-(s + w₀))) g⁻¹ := by
      funext g
      simp only [zetaIntegrand, hΞ₂, inv_inv, detPow_inv, neg_neg, ← hw₀]
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hI.comp_inv
    · have hconv2 : MellinConvergent J₂ (-(s + w₀)) := by
        refine mellinConvergent_of_bound hJ₂c (V := V) (fun t ht => ?_) hint
        simp only [hJ₂, dif_pos ht]
        exact norm_thetaPairing_le μ ⟨t, ht⟩ fun x y => hbB ⟨t, ht⟩ x y
      have hconv : MellinConvergent J' (s + w₀) := by
        have h := (MellinConvergent.comp_rpow (f := J₂) (s := s + w₀) (a := -1)
          (by norm_num)).2 (by
            rw [show (s + w₀) / ((-1 : ℝ) : ℂ) = -(s + w₀) by push_cast; ring]
            exact hconv2)
        unfold MellinConvergent at h ⊢
        refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
        simp only [hJ', Real.rpow_neg_one]
      show ∫ g, zetaIntegrand (adelicMatrixFourier K Φ) (fun g => matrixCoeff μ φ₁ φ₂ g⁻¹) s g ∂ν =
        (c : ℂ) * Λw' (s + w₀)
      rw [hfun, integral_comp_inv ν hn0 (fun h => Ξ₂ h * matrixCoeff μ φ₁ φ₂ h * detPow h (-(s + w₀))), hEq]
      show (c : ℂ) * mellin J₂ (-(s + w₀)) = (c : ℂ) * Λw' (s + w₀)
      rw [hΛ'eq _ hconv, hJ', mellin_comp_inv]
  · intro s
    simp only
    rw [hfe]
    congr 2
    rw [hw₀]
    push_cast
    ring
end GroundTheory.Automorphic.GJGlobal
