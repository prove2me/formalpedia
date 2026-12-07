-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.x1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:47.282233+00:00
-- url     : https://prove2.me/submissions/a2fda788-6135-431b-9ab9-2d7a16c47867

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_cb.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalytic
import Theorems.hex_d7.hex_d0.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_eq_zero_of_mul_eq_zero
import Theorems.hex_31.hex_31.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_one_sub_two_cpow_ne
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_strip_alg
import Theorems.hex_60.hex_ac.Thm_P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_mul__bef52b9ecc00
import Theorems.hex_28.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_inv__b6641d7d5f3c
import Theorems.hex_2d.hex_ba.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_localChar_inv
import Theorems.hex_1b.hex_2e.Thm_GlobalTheory_CompanionTheory_RankinSelbergRotation_a1
import Theorems.hex_bd.hex_79.Thm_GlobalTheory_CompanionTheory_RankinSelbergRotation_sF_mem
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_aa.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_matEquiv_apply
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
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
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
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
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_mk
import Theorems.hex_5c.hex_b1.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_apply
import Theorems.hex_02.hex_39.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_symm_apply
import Theorems.hex_95.hex_a8.Thm_GroundTheory_Global_Cyclotomic_val_unitsPadicEquiv_apply
import Theorems.hex_62.hex_f0.Thm_GroundTheory_Global_FiniteSubfield_coe_openSubgroup
import Theorems.hex_b1.hex_34.Thm_GroundTheory_Global_FiniteSubfield_quotientGaloisEquiv_mk
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_19.hex_3c.Thm_GroundTheory_Global_IdeleClassLimit_classFieldTheory_deg
import Theorems.hex_e4.hex_07.Thm_GroundTheory_Global_IdeleClassLimit_coe_coe_kerEquiv
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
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
import Theorems.hex_53.hex_31.Thm_GroundTheory_Global_IdeleMap_continuousIdeleMap_apply
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
import Theorems.hex_eb.hex_4b.Thm_GroundTheory_Global_RationalSymbol_quotientPositiveRealFactorEquiv_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_5d.hex_d8.Thm_GroundTheory_Global_charBar_restrictNormalHom
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_8a.hex_a7.Thm_GroundTheory_Global_coe_toCircleHom
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_85.hex_b5.Thm_GroundTheory_Global_divisorSum_bot
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_13.hex_f0.Thm_GroundTheory_Global_idealDivisors_bot
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_ff.hex_84.Thm_GroundTheory_Global_reciprocityMapEquiv_mk
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_f6.hex_f3.Thm_GroundTheory_Global_restrictAb_artinMap
import Theorems.hex_59.hex_10.Thm_GroundTheory_Global_restrictScalarsHom_apply
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_82.hex_17.Thm_GroundTheory_LocalField_charRep_apply
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_5d.hex_15.Thm_GroundTheory_LocalField_coe_integerEquivOfVle
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_20.hex_2a.Thm_GroundTheory_LocalField_fixingSubgroupHomeomorph_apply
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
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
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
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
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_symm_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.val_unitsPadicEquiv_apply
attribute [local simp] GroundTheory.Global.CyclotomicSymbol.ideleClassSymbol_mk
attribute [local simp] GroundTheory.Global.FiniteSubfield.coe_openSubgroup
attribute [local simp] GroundTheory.Global.FiniteSubfield.quotientGaloisEquiv_mk
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleClassLimit.classFieldTheory_deg
attribute [local simp] GroundTheory.Global.IdeleClassLimit.coe_coe_kerEquiv
attribute [local simp] GroundTheory.Global.IdeleClassLimit.lift_of
attribute [local simp] GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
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
attribute [local simp] GroundTheory.Global.IdeleMap.continuousIdeleMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RationalSymbol.coe_primeRat
attribute [local simp] GroundTheory.Global.RationalSymbol.quotientPositiveRealFactorEquiv_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.charBar_restrictNormalHom
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coe_toCircleHom
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.divisorSum_bot
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.idealDivisors_bot
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.reciprocityMapEquiv_mk
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.restrictAb_artinMap
attribute [local simp] GroundTheory.Global.restrictScalarsHom_apply
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.charRep_apply
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_integerEquivOfVle
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
namespace GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
theorem _root_.solution (hL2 : Ad3.Loc2) (hB : B0) (h9 : A9) (h9g : LocalGammaFunctionalEquation) (h10 : A10) (h11 : A11) (hH : H1) (hF0 : F0b)
    (hF1 : F1) (hX0 : X0) (hXg : RealPlaceGammaFactors) (hXa : HalfPlaneAnalyticIdentities) : X1 := by
  intro k N _ hk χ hχ f a hf ha ω φ hOm hLift hP μ₁ μ₂ φ₀ hM D hDk hDν hDb c δ S hAdm Λ Λ' hC hC'
  obtain ⟨hB1, -, -, -, -, ⟨m, hm⟩, -, -⟩ := hB
  have hstd : ∀ v : Pl, IsStd (localAdelicChar ℚ v) := fun v => (hB1 v).1
  have hu : ∀ (c : HeckeCharacter ℚ) (v : Pl), IsUnit1 (localChar c v) := fun c v => (hB1 v).2.2.2.2.2.2 c
  have hk1 : 1 ≤ k := by omega
  have hSb : ∀ v, pOf v ∣ N → v ∈ S := fun v h => hAdm.bad ((hDb v).2 h)
  have hsign : ∏ v ∈ S, ((localChar ω v (-1) : ℂˣ) : ℂ) = (-1) ^ k :=
    (hF0 k N χ hχ (hF1 k N χ f a hf ha.2.1 ω hOm).1 ω hOm).sign S hSb
  obtain ⟨L, L', hLd, hL'd, hLs, hLfe, hL1, hL1'⟩ := hH c δ S hAdm.fin hAdm.sgn hAdm.unr
  have hXg' := hXg k δ hk1
  have hW : ∀ v, W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) ∈ V2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) :=
    fun v => Submodule.subset_span ⟨φ₀ v, hM.sb v, rfl⟩
  have hW' : ∀ v (x : Qv v), (fun g => W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (g * uni2 x)) ∈
      V2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) :=
    fun v x => (hL2 (Qv v) _ (hstd v) (μ₁ v) (μ₂ v) (hM.u₁ v) (hM.u₂ v)).1.stable _ (hW v) (uni2 x)
  have hZSd : ∀ (c : HeckeCharacter ℚ) (x : ∀ v : S, Qv v.1) (Ψ : ∀ v : S, (Fin 2 → Qv v.1) → ℂ), (∀ v, SB (Ψ v)) →
      DifferentiableOn ℂ (ZS m μ₁ μ₂ φ₀ S x Ψ c) {s | 0 < s.re} := by
    intro c x Ψ hΨ
    refine DifferentiableOn.fun_finset_prod (fun v _ => ?_)
    haveI := (hm v.1).1
    haveI := (hm v.1).2
    exact ((h10 (Qv v.1) _ (hstd v.1) (m v.1) (μ₁ v.1) (μ₂ v.1) (localChar c v.1) (hM.u₁ _) (hM.u₂ _) (hu c _) _
      (hW _) _ (hW' _ (x v))).2 (Ψ v) (hΨ v)).2
  have hex : ∀ s₀ : ℂ, 0 < s₀.re → ∃ (x : ∀ v : S, Qv v.1) (Ψ : ∀ v : S, (Fin 2 → Qv v.1) → ℂ),
      (∀ v, SB (Ψ v)) ∧ ZS m μ₁ μ₂ φ₀ S x Ψ c s₀ ≠ 0 := by
    intro s₀ hs₀
    have h : ∀ v : S, ∃ (x : Qv v.1) (Ψ : (Fin 2 → Qv v.1) → ℂ), SB Ψ ∧
        Zv (m v.1) (W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1))
          (fun g => W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1) (g * uni2 x)) Ψ (localChar c v.1) s₀ ≠ 0 := by
      intro v
      haveI := (hm v.1).1
      haveI := (hm v.1).2
      exact h11 (Qv v.1) _ (hstd v.1) (m v.1) (μ₁ v.1) (μ₂ v.1) (localChar c v.1) (hM.u₁ _) (hM.u₂ _) (hu c _) _
        (hW _) (by rw [hM.one]; exact one_ne_zero) s₀ hs₀
    choose x Ψ hΨ hZ using h
    exact ⟨x, Ψ, hΨ, Finset.prod_ne_zero_iff.2 fun v _ => hZ v⟩
  have hgne : ∀ (v : Pl) (s : ℂ), Strip s → gam (localAdelicChar ℚ v) (localChar c v) s ≠ 0 := by
    intro v s hs h0
    have h := (h9g (Qv v) _ (hstd v) (localChar c v) (hu c v)).2 s hs
    rw [h0, zero_mul] at h
    exact Units.ne_zero _ h.symm
  have hgS : ∀ s, gamS D c δ S s = gamR k δ s *
      ∏ v ∈ S, gam3 (localAdelicChar ℚ v) (μ₁ v * (μ₂ v)⁻¹) (localChar c v) s := by
    intro s
    simp only [gamS, hDk, hDν]
  have pack : ∀ (x : ∀ v : S, Qv v.1) (Ψ : ∀ v : S, (Fin 2 → Qv v.1) → ℂ), (∀ v, SB (Ψ v)) →
      (∀ s : ℂ, 1 / 4 < s.re → s.re < 3 / 4 → L' (1 - s) * ZS m μ₁ μ₂ φ₀ S x Ψ c s *
        (-s * Λ s - (s - 1) * gamS D c δ S s * Λ' (1 - s)) = 0) ∧
      (ZS m μ₁ μ₂ φ₀ S x Ψ c 1 ≠ 0 → Dih a ∨ Λ 1 = 0) := by
    intro x Ψ hΨ
    obtain ⟨C, E, E', hC0, hEd, hE'd, hEs, hEfe, hE1⟩ := hX0 k N hk χ hχ f a hf ha ω φ hOm hLift hP μ₁ μ₂ φ₀ hM m hm
      S hSb c δ hAdm.fin hAdm.sgn hAdm.unr x Ψ hΨ
    have hΨ' : ∀ v : S, SB (sF (localAdelicChar ℚ v.1) (Ψ v)) := fun v => RankinSelbergRotation.sF_mem (hstd v.1) (hΨ v)
    have a1 := hXa E Λ L (fun s => C * GG k s * ZS m μ₁ μ₂ φ₀ S x Ψ c s)
      (fun s => ∏' v : {v : Pl // v ∉ S}, lf3 (μ₁ v.1 * (μ₂ v.1)⁻¹) (localChar c v.1) s) (Lp c S) hEd hC.1 hLd
      (((differentiableOn_const C).mul hXg'.1).mul (hZSd c x Ψ hΨ))
      (fun s hs => ⟨(hEs s hs).1, by rw [hC.2.2 s hs]; simp only [eul, hDν], (hLs s hs).1⟩)
    have a2 := hXa E' Λ' L' (fun s => C * GG k s * ZS m μ₁ μ₂ φ₀ S x (fun v => sF (localAdelicChar ℚ v.1) (Ψ v)) c⁻¹ s)
      (fun s => ∏' v : {v : Pl // v ∉ S}, lf3 (μ₁ v.1 * (μ₂ v.1)⁻¹) (localChar c⁻¹ v.1) s) (Lp c⁻¹ S) hE'd hC'.1 hL'd
      (((differentiableOn_const C).mul hXg'.1).mul (hZSd c⁻¹ x _ hΨ'))
      (fun s hs => ⟨(hEs s hs).2, by rw [hC'.2.2 s hs]; simp only [eul, hDν], (hLs s hs).2.1⟩)
    refine ⟨fun s h1 h2 => ?_, fun hZ1 => ?_⟩
    · have hs : Strip s := ⟨by linarith, by linarith⟩
      have hre : 1 / 4 < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have e1 := a1.1 s h1
      have e2 := a2.1 (1 - s) hre
      have e2' : s ^ 2 * E' (1 - s) = (1 - 2 ^ s) * (C * GG k (1 - s) *
          ZS m μ₁ μ₂ φ₀ S x (fun v => sF (localAdelicChar ℚ v.1) (Ψ v)) c⁻¹ (1 - s)) * Λ' (1 - s) * L' (1 - s) := by
        have h3 : (1 - s - 1) ^ 2 = s ^ 2 := by ring
        have h4 : (1 : ℂ) - (1 - s) = s := by ring
        rw [h3, h4] at e2
        exact e2
      have e6 : ZS m μ₁ μ₂ φ₀ S x (fun v => sF (localAdelicChar ℚ v.1) (Ψ v)) c⁻¹ (1 - s) =
          (-1) ^ k * (∏ v ∈ S, gam (localAdelicChar ℚ v) (localChar c v) s) *
            (∏ v ∈ S, gam3 (localAdelicChar ℚ v) (μ₁ v * (μ₂ v)⁻¹) (localChar c v) s) * ZS m μ₁ μ₂ φ₀ S x Ψ c s := by
        have hv : ∀ v : S, Zv (m v.1) (W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1))
            (fun g => W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1) (g * uni2 (x v)))
            (sF (localAdelicChar ℚ v.1) (Ψ v)) (localChar c⁻¹ v.1) (1 - s) =
            ((localChar ω v.1 (-1) : ℂˣ) : ℂ) * gam (localAdelicChar ℚ v.1) (localChar c v.1) s *
              gam3 (localAdelicChar ℚ v.1) (μ₁ v.1 * (μ₂ v.1)⁻¹) (localChar c v.1) s *
              Zv (m v.1) (W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1))
                (fun g => W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1) (g * uni2 (x v)))
                (Ψ v) (localChar c v.1) s := by
          intro v
          haveI := (hm v.1).1
          haveI := (hm v.1).2
          rw [localChar_inv, ← hM.mul v.1]
          exact h9 (Qv v.1) _ (hstd v.1) (m v.1) (μ₁ v.1) (μ₂ v.1) (localChar c v.1) (hM.u₁ _) (hM.u₂ _) (hu c _)
            (φ₀ v.1) (Ψ v) (hM.sb _) (hΨ v) (x v) s hs
        have p1 := Finset.prod_coe_sort S (fun v => ((localChar ω v (-1) : ℂˣ) : ℂ))
        have p2 := Finset.prod_coe_sort S (fun v => gam (localAdelicChar ℚ v) (localChar c v) s)
        have p3 := Finset.prod_coe_sort S
          (fun v => gam3 (localAdelicChar ℚ v) (μ₁ v * (μ₂ v)⁻¹) (localChar c v) s)
        rw [← hsign, ← p1, ← p2, ← p3]
        simp only [ZS]
        rw [Finset.prod_congr rfl (fun v _ => hv v), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_mul_distrib]
      have hBf : (if δ then -Complex.I else 1) * Complex.Gammaℝ (1 - s + if δ then 1 else 0) ≠ 0 := by
        refine mul_ne_zero ?_ (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
        · cases δ <;> simp
        · cases δ <;> simp <;> linarith [hs.2]
      have hgm : ∏ v ∈ S, gam (localAdelicChar ℚ v) (localChar c v) s ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun v _ => hgne v s hs
      have hs1 : s - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith [hs.2]
      rw [hgS]
      have hre0 : 0 < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [hs.2]
      exact strip_alg e1 e2' (hEfe s hs) e6 (hLfe s hs) (hXg'.2.2.2 s hs) (one_sub_two_cpow_ne hs.1)
        (one_sub_two_cpow_ne hre0) hC0
        (hXg'.2.1 s hs.1) hs1 hBf hgm
    · have hZ1' : C * GG k 1 * ZS m μ₁ μ₂ φ₀ S x Ψ c 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hC0 (hXg'.2.1 1 (by simp))) hZ1
      have b := a1.2 hZ1'
      by_cases hc : c = 1
      · exact Or.inr (b.1 (hL1 hc))
      · obtain ⟨h0, h1⟩ := hL1' hc
        by_cases hE : E 1 = 0
        · exact Or.inr (b.2 h0 h1 hE)
        · exact Or.inl (hE1 hE hc)
  have hgSd : DifferentiableOn ℂ (gamS D c δ S) {s | Strip s} := by
    have hfun : gamS D c δ S = fun s => gamR k δ s *
        ∏ v ∈ S, gam3 (localAdelicChar ℚ v) (μ₁ v * (μ₂ v)⁻¹) (localChar c v) s := funext hgS
    rw [hfun]
    refine hXg'.2.2.1.mul (DifferentiableOn.fun_finset_prod fun v _ => ?_)
    have hd : ∀ ν : (Qv v)ˣ →* ℂˣ, IsUnit1 ν → DifferentiableOn ℂ (gam (localAdelicChar ℚ v) ν) {s | Strip s} :=
      fun ν hν => (h9g (Qv v) _ (hstd v) ν hν).1
    have hν : IsUnit1 (μ₁ v * (μ₂ v)⁻¹) := IsUnit1.mul' (hM.u₁ v) (IsUnit1.inv' (hM.u₂ v))
    exact ((hd _ (IsUnit1.mul' hν (hu c v))).mul (hd _ (hu c v))).mul (hd _ (IsUnit1.mul' (IsUnit1.inv' hν) (hu c v)))
  have hU : IsOpen {s : ℂ | 1 / 4 < s.re ∧ s.re < 3 / 4} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  refine ⟨fun s₀ h1 h2 => ?_, ?_⟩
  · obtain ⟨x, Ψ, hΨ, hZ⟩ := hex s₀ (by linarith)
    have hLf : Differentiable ℂ fun s => L' (1 - s) := hL'd.comp (differentiable_const _ |>.sub differentiable_id)
    have hne : L' (1 - (-1)) ≠ 0 := by
      have h2' := (hLs 2 (by simp)).2.2
      have h3 : (1 : ℂ) - (-1) = 2 := by norm_num
      rwa [h3]
    have hTc : ContinuousOn (ZS m μ₁ μ₂ φ₀ S x Ψ c) {s : ℂ | 1 / 4 < s.re ∧ s.re < 3 / 4} :=
      ((hZSd c x Ψ hΨ).continuousOn).mono fun s hs => by
        have := hs.1
        show 0 < s.re
        linarith
    have hΛc : ContinuousOn Λ {s : ℂ | 1 / 4 < s.re ∧ s.re < 3 / 4} :=
      hC.1.continuousOn.mono fun s hs => hs.1
    have hΛ'c : ContinuousOn (fun s => Λ' (1 - s)) {s : ℂ | 1 / 4 < s.re ∧ s.re < 3 / 4} :=
      hC'.1.continuousOn.comp (continuousOn_const.sub continuousOn_id) fun s hs => by
        have := hs.2
        show 1 / 4 < (1 - s).re
        simp only [Complex.sub_re, Complex.one_re]
        linarith
    have hgc : ContinuousOn (gamS D c δ S) {s : ℂ | 1 / 4 < s.re ∧ s.re < 3 / 4} :=
      hgSd.continuousOn.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hDc : ContinuousOn (fun s => -s * Λ s - (s - 1) * gamS D c δ S s * Λ' (1 - s))
        {s : ℂ | 1 / 4 < s.re ∧ s.re < 3 / 4} :=
      (continuousOn_id.neg.mul hΛc).sub (((continuousOn_id.sub continuousOn_const).mul hgc).mul hΛ'c)
    have hz := eq_zero_of_mul_eq_zero hU (s₀ := s₀) ⟨h1, h2⟩ hLf hne hTc hZ hDc
      (fun s hs => (pack x Ψ hΨ).1 s hs.1 hs.2)
    exact sub_eq_zero.1 hz
  · obtain ⟨x, Ψ, hΨ, hZ⟩ := hex 1 (by simp)
    exact (pack x Ψ hΨ).2 hZ
end GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
