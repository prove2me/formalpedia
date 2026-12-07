-- Prove2me | Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:56:16.819038+00:00
-- url     : https://prove2.me/theorems/b2af077f-7aff-5982-a808-97f2a9427904
-- title:
--   Face Map Comp Succ Above Cast Succ
-- statement:
--   Definitions and structural lemmas for Face Map Comp Succ Above Cast Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/FaceMapCompSuccAboveCastSucc.lean

import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_aa.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_matEquiv_apply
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
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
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
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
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
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
namespace Ad3.S
def ee (x : ℂ) : ℂ := exp (2 * π * I * x)
def th (P : ℤ → ℂ) (ν : ℕ) (z : ℂ) : ℂ := ∑' n : ℤ, P n * (n : ℂ) ^ ν * ee ((n : ℂ) ^ 2 * z)
def GS (r : ℤ) (d : ℕ) : ℂ := ∑ x ∈ Finset.range d, ee (r * (x : ℂ) ^ 2 / d)
def KK (α β : ℂ) (y t : ℝ) : ℂ := ((y : ℂ) - I * t) ^ (-α) * ((y : ℂ) + I * t) ^ (-β)
def Phi (α β : ℂ) (ξ : ℝ) : ℂ := ∫ t : ℝ, KK α β 1 t * ee (-(ξ * t))
def al (k ν : ℕ) (s : ℂ) : ℂ := (s - k + ν + 1) / 2
def be (k ν : ℕ) (s : ℂ) : ℂ := (s + k - ν) / 2
def om (k ν : ℕ) (s : ℂ) : ℂ := (s + k + ν + 1) / 2
def NN (n : ℤ) (e : ℕ) : ℕ := ((Finset.range e).filter fun x : ℕ => (e : ℤ) ∣ (x : ℤ) ^ 2 - n).card
def RR (n : ℤ) (d : ℕ) : ℂ := ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d), GS r d * ee (-(n * r / d))
def Idx (L : ℕ) : Type := {p : ℕ × ℤ // 0 < p.1 ∧ IsCoprime ((L : ℤ) * p.2) (p.1 : ℤ)}
variable {M : ℕ}
def tm (c : DirichletCharacter ℂ M) (k ν : ℕ) (s : ℂ) (v : ℂ) (p : ℕ × ℤ) : ℂ :=
  c (p.1 : ZMod M) * (p.1 : ℂ) ^ (-(s + 1)) * GS p.2 p.1 * KK (al k ν s) (be k ν s) v.im (v.re - p.2 / p.1)
def Ep (c : DirichletCharacter ℂ M) (k ν : ℕ) (s : ℂ) (v : ℂ) : ℂ := ∑' p : Idx (4 * M ^ 2), tm c k ν s v p.1
def Dn (c : DirichletCharacter ℂ M) (n : ℤ) (s : ℂ) : ℂ := ∑' d : ℕ, c (d : ZMod M) * RR n d * (d : ℂ) ^ (-(s + 1))
def pref (L k ν : ℕ) (s : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ om k ν s * (L : ℂ) ^ (-(s + 1 / 2)) / KK (al k ν s) (be k ν s) (-1 / (z : ℂ)).im (-1 / (z : ℂ)).re
def Ht (z : ℍ) : ℝ := (1 + ‖(z : ℂ)‖ ^ 2) / z.im
def strip : Set ℍ := {z | 0 ≤ z.re ∧ z.re < 1}
def FF (f : ℍ → ℂ) (ψ : DirichletCharacter ℂ M) (k ν : ℕ) (s : ℂ) (z : ℍ) : ℂ :=
  f z * conj (th (fun n => ψ⁻¹ (n : ZMod M)) ν z) * (z.im : ℂ) ^ om k ν s
def HP (a : ℝ) : Set ℂ := {s | a < s.re}
def T1 : Prop := ∀ (Q : ℤ → ℂ) (m ν : ℕ) (τ : ℂ), 0 < m → ν ≤ 1 → 0 < τ.im → (∀ x, Q (x + m) = Q x) →
  th Q ν τ = (-2 * I * τ) ^ (-(1 / 2 : ℂ)) * ((2 * τ * m) ^ ν)⁻¹ * (m : ℂ)⁻¹ *
    ∑' n : ℤ, (∑ x ∈ Finset.range m, Q x * ee (n * x / m)) * (n : ℂ) ^ ν * ee (-((n : ℂ) ^ 2 / (4 * (m : ℂ) ^ 2 * τ)))
def T2 : Prop := ∀ (M d : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M) (a b c' n : ℤ), 0 < d →
  a * d - b * (4 * (M : ℤ) ^ 2 * c') = 1 →
  ∑ x ∈ Finset.range (M * d), ψ (x : ZMod M) * ee (b * (x : ℂ) ^ 2 / d) * ee (n * x / ((M * d : ℕ) : ℂ)) =
    ψ (d : ZMod M) * GS b d * ee (c' * (n : ℂ) ^ 2 / d) * ∑ x ∈ Finset.range M, ψ (x : ZMod M) * ee (n * x / M)
def T3 : Prop := ∀ (M d ν : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M) (c' : ℤ) (γ : SL(2, ℤ)) (z : ℍ), 0 < d → ν ≤ 1 →
  γ 1 0 = 4 * (M : ℤ) ^ 2 * c' → γ 1 1 = d →
  th (fun n => ψ (n : ZMod M)) ν (γ • z : ℍ) =
    ψ (d : ZMod M) * GS (γ 0 1) d * (d : ℂ) ^ (-(1 / 2 : ℂ)) * (-I * (d * (-1 / (z : ℂ)) - γ 1 0)) ^ (1 / 2 : ℂ) *
      (-I * (-1 / (z : ℂ))) ^ (-(1 / 2 : ℂ)) * ((d * (-1 / (z : ℂ)) - γ 1 0) / (-1 / (z : ℂ))) ^ ν *
      th (fun n => ψ (n : ZMod M)) ν z
def T4 : Prop := ∀ (M d : ℕ) (a b c' : ℤ), 0 < d → a * d - b * (4 * (M : ℤ) ^ 2 * c') = 1 → conj (GS b d) = GS c' d
def T5 : Prop := ∀ (k N M ν d : ℕ) [NeZero N] [NeZero M] (hM : N ∣ M) (χ : DirichletCharacter ℂ N) f a, IsForm k N χ f a →
  ∀ (c : DirichletCharacter ℂ M) (c' : ℤ) (γ : SL(2, ℤ)) (z : ℍ) (s : ℂ), 0 < d → ν ≤ 1 →
  γ 1 0 = 4 * (M : ℤ) ^ 2 * c' → γ 1 1 = d →
  FF f (c * DirichletCharacter.changeLevel hM χ⁻¹) k ν s (γ • z) =
    f z * conj (th (fun n => (c * DirichletCharacter.changeLevel hM χ⁻¹)⁻¹ (n : ZMod M)) ν z) * pref (4 * M ^ 2) k ν s z *
      tm c k ν s (-1 / (z : ℂ) / ((4 * M ^ 2 : ℕ) : ℂ)) (d, c')
def IsWt (L : ℕ) (β : ℍ → ℝ) : Prop := Measurable β ∧ (∀ z, 0 ≤ β z ∧ β z ≤ 1) ∧
  ∀ z, HasSum (fun γ : Gamma0 L => β ((γ : SL(2, ℤ)) • z)) 2
def U0 : Prop := ∀ L : ℕ, 0 < L → ∃ β, IsWt L β ∧ ∃ T : Finset SL(2, ℤ), ∀ z, β z ≠ 0 → ∃ σ ∈ T, σ⁻¹ • z ∈ 𝒟
def U1 : Prop := ∀ L : ℕ, 2 ≤ L → ∀ β, IsWt L β → ∀ γ : Idx L → SL(2, ℤ),
  (∀ p, γ p 1 0 = L * p.1.2 ∧ γ p 1 1 = p.1.1) → ∀ F : ℍ → ℂ, Measurable F → (∀ z, F ((1 : ℝ) +ᵥ z) = F z) →
  IntegrableOn F strip → ∫ z in strip, F z = ∫ z, (β z : ℂ) * ∑' p, F (γ p • z)
def B1 : Prop := ∀ (k N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) f a, IsForm k N χ f a → a 0 = 0 ∧ ∃ C : ℝ,
  (∀ z : ℍ, ‖f z‖ ≤ C * z.im ^ (-(k : ℝ) / 2)) ∧ (∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2)) ∧
    ∀ z : ℍ, 1 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-z.im)
def B2 : Prop := ∀ (P : ℤ → ℂ) (ν : ℕ), ν ≤ 1 → P 0 = 0 → (∀ n, ‖P n‖ ≤ 1) →
  (Continuous fun z : ℍ => th P ν z) ∧ (∀ z : ℍ, th P ν (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = th P ν z) ∧
  (∀ z : ℍ, Summable fun n : ℤ => ‖P n * (n : ℂ) ^ ν * ee ((n : ℂ) ^ 2 * z)‖) ∧
    ∃ C : ℝ, ∀ z : ℍ, ‖th P ν z‖ ≤ C * z.im ^ (-((ν : ℝ) + 1) / 2)
def HorizontalIntegralTwisted : Prop := ∀ (k N M ν : ℕ) [NeZero N] [NeZero M], 2 ≤ M → ∀ (χ : DirichletCharacter ℂ N) f a, IsForm k N χ f a →
  ∀ ψ : DirichletCharacter ℂ M, ν ≤ 1 → ψ (-1) = (-1) ^ ν → ∀ (y : ℝ) (hy : 0 < y),
  HasSum (fun n : ℕ => 2 * (ψ (n : ZMod M) * a (n ^ 2)) * (n : ℂ) ^ ν * (Real.exp (-(4 * π * (n : ℝ) ^ 2 * y)) : ℂ))
    (∫ x in (0 : ℝ)..1, f ⟨x + y * I, by simpa using hy⟩ * conj (th (fun n => ψ⁻¹ (n : ZMod M)) ν (x + y * I)))
def U2 : Prop := ∀ (k N M ν : ℕ) [NeZero N] [NeZero M], 2 ≤ M → 3 ≤ k → ∀ (χ : DirichletCharacter ℂ N) f a,
  IsForm k N χ f a → ∀ ψ : DirichletCharacter ℂ M, ν ≤ 1 → ψ (-1) = (-1) ^ ν → ∀ s : ℂ, 2 < s.re →
  IntegrableOn (FF f ψ k ν s) strip ∧ ∫ z in strip, FF f ψ k ν s z =
    2 * Gamma (om k ν s - 1) * (4 * π : ℂ) ^ (1 - om k ν s) * LSeries (fun n => ψ n * a (n ^ 2)) (s + k - 1)
def D1 : Prop := ∀ (k N : ℕ) [NeZero N] (f : CuspForm (Gamma1 N) (k : ℤ)) (σ : SL(2, ℤ)) (A : ℕ),
  IntegrableOn (fun z : ℍ => ‖f z‖ * Ht z ^ A) {z | σ⁻¹ • z ∈ 𝒟}
def LB : Prop := ∃ C : ℝ, ∀ (q : ℕ) (Φ : ℕ → ℂ), 0 < q → (∀ n, Φ (n + q) = Φ n) → (∀ n, ‖Φ n‖ ≤ 1) →
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (HP (-1)) ∧ (∀ s : ℂ, 1 < s.re → G s = (s - 1) * LSeries Φ s) ∧
    ∀ s : ℂ, -1 / 2 ≤ s.re → ‖G s‖ ≤ C * (q : ℝ) ^ 2 * (1 + ‖s‖) ^ 4
def N1 : Prop := ∀ (n : ℤ) (d : ℕ), 0 < d → RR n d = d * ∑ e ∈ d.divisors, ((μ (d / e) : ℤ) : ℂ) * (NN n e : ℂ)
def N2 : Prop := ∀ n : ℤ, NN n 1 = 1 ∧ (∀ e, NN n e ≤ e) ∧ (∀ e e', Nat.Coprime e e' → NN n (e * e') = NN n e * NN n e') ∧
  ∀ p j : ℕ, p.Prime → p ≠ 2 → ((¬ (p : ℤ) ∣ n → (NN n (p ^ (j + 1)) : ℤ) = 1 + J(n | p)) ∧
    (n ≠ 0 → NN n (p ^ j) ≤ 2 * p ^ n.natAbs.factorization p) ∧ (n = 0 → NN n (p ^ j) = p ^ (j / 2)))
def A2 : Prop := ∀ (M : ℕ) [NeZero M] (c : DirichletCharacter ℂ M) (n : ℤ) (s : ℂ), 2 < s.re →
  (Summable fun d : ℕ => ‖c (d : ZMod M) * RR n d * (d : ℂ) ^ (-(s + 1))‖) ∧
  HasProd (fun p : Nat.Primes => (∑' j : ℕ, (NN n ((p : ℕ) ^ j) : ℂ) * (c ((p : ℕ) : ZMod M) * ((p : ℕ) : ℂ) ^ (-s)) ^ j) /
      (1 + c ((p : ℕ) : ZMod M) * ((p : ℕ) : ℂ) ^ (-s)))
    (DirichletCharacter.LFunction (c ^ 2) (2 * s) * Dn c n s)
def A1 : Prop := ∀ (M : ℕ) [NeZero M], 2 ∣ M → ∀ c : DirichletCharacter ℂ M, ∃ (C : ℝ) (B : ℕ), ∀ n : ℤ, n ≠ 0 →
  ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (HP (1 / 4)) ∧
    (∀ s : ℂ, 2 < s.re → A s = (s - 1) * DirichletCharacter.LFunction (c ^ 2) (2 * s) * Dn c n s) ∧
    ∀ s : ℂ, 1 / 4 < s.re → ‖A s‖ ≤ C * |(n : ℝ)| ^ B * (1 + ‖s‖) ^ 4
def A0 : Prop := ∀ (M : ℕ) [NeZero M], 2 ∣ M → ∀ c : DirichletCharacter ℂ M, ∃ (C : ℝ) (A : ℂ → ℂ),
  DifferentiableOn ℂ A (HP (1 / 4)) ∧
    (∀ s : ℂ, 2 < s.re → (s - 1 / 2) * A s = (s - 1) * DirichletCharacter.LFunction (c ^ 2) (2 * s) * Dn c 0 s) ∧
    ∀ s : ℂ, 1 / 4 < s.re → ‖A s‖ ≤ C * (1 + ‖s‖) ^ 4
def W0 : Prop := ∀ a b : ℝ,
  (∀ ξ : ℝ, DifferentiableOn ℂ (fun s : ℂ => Phi (s / 2 + a) (s / 2 + b) ξ) (HP (1 - a - b))) ∧
  (∀ s ∈ HP (1 - a - b), (Integrable fun t => KK (s / 2 + a) (s / 2 + b) 1 t) ∧
    Continuous fun ξ => Phi (s / 2 + a) (s / 2 + b) ξ) ∧
  ∀ δ B : ℝ, 0 < δ → ∃ C : ℝ, ∀ (s : ℂ) (ξ : ℝ), 1 - a - b + δ ≤ s.re → s.re ≤ B →
    ‖Phi (s / 2 + a) (s / 2 + b) ξ‖ ≤ C * Real.exp (C * s.im ^ 2)
def W1 : Prop := ∀ α β : ℂ, 1 < (α + β).re →
  (∀ ξ : ℝ, 2 * π * ξ * Phi α β ξ = α * Phi (α + 1) β ξ - β * Phi α (β + 1) ξ) ∧
    (α + β - 1) * Phi α β 0 = 2 * α * Phi (α + 1) β 0
def W2 : Prop := ∀ (m : ℕ) (a b : ℝ), ∃ Ψ : ℂ → ℝ → ℂ,
  (∀ ξ, DifferentiableOn ℂ (fun s => Ψ s ξ) (HP (1 - a - b - m))) ∧ (∀ s ∈ HP (1 - a - b - m), Measurable (Ψ s)) ∧
  (∀ s ∈ HP (1 - a - b), ∀ ξ, ξ ≠ 0 → Ψ s ξ = Phi (s / 2 + a) (s / 2 + b) ξ) ∧
  ∀ δ B : ℝ, 0 < δ → ∃ C : ℝ, ∀ (s : ℂ) (ξ : ℝ), ξ ≠ 0 → 1 - a - b - m + δ ≤ s.re → s.re ≤ B →
    ‖Ψ s ξ‖ ≤ C * Real.exp (C * s.im ^ 2) / |ξ| ^ m
def P1 : Prop := ∀ (s α β : ℂ) (a b y : ℝ), α = s / 2 + a → β = s / 2 + b → 1 < (α + β).re → 0 < y →
  (∃ C : ℝ, ∀ t : ℝ, (Summable fun j : ℤ => ‖KK α β y (t - j)‖) ∧ ∑' j : ℤ, ‖KK α β y (t - j)‖ ≤ C) ∧
  (Summable fun n : ℤ => ‖Phi α β (n * y)‖) ∧
  ∀ t : ℝ, ∑' j : ℤ, KK α β y (t - j) = ∑' n : ℤ, (y : ℂ) ^ (1 - α - β) * Phi α β (n * y) * ee (n * t)
def P2 : Prop := ∀ (M k ν : ℕ) [NeZero M], 2 ∣ M → ∀ (c : DirichletCharacter ℂ M) (s v : ℂ), 2 < s.re → 0 < v.im →
  Ep c k ν s v = ∑' n : ℤ, Dn c n s * (v.im : ℂ) ^ (1 / 2 - s) * Phi (al k ν s) (be k ν s) (n * v.im) * ee (n * v.re)
def E0 : Prop := ∀ (M k ν : ℕ) [NeZero M], 2 ∣ M → ∀ c : DirichletCharacter ℂ M, ∃ Es : ℂ → ℂ → ℂ,
  (∀ v : ℂ, 0 < v.im → DifferentiableOn ℂ (fun s => Es s v) (HP (1 / 4))) ∧ (∀ s ∈ HP (1 / 4), Measurable (Es s)) ∧
  (∀ s v : ℂ, 2 < s.re → 0 < v.im → Es s v = (s - 1) * DirichletCharacter.LFunction (c ^ 2) (2 * s) * Ep c k ν s v) ∧
  ∀ b : ℝ, ∃ (C : ℝ) (A : ℕ), ∀ s v : ℂ, 1 / 4 < s.re → s.re ≤ b → 0 < v.im →
    ‖Es s v‖ ≤ C * Real.exp (C * s.im ^ 2) * (v.im ^ A + v.im⁻¹ ^ A)
def PR : Prop := ∀ L k ν : ℕ, 0 < L → (∀ z, Differentiable ℂ fun s => pref L k ν s z) ∧ (∀ s, Measurable (pref L k ν s)) ∧
  (∀ b : ℝ, ∃ (C : ℝ) (A : ℕ), ∀ (s : ℂ) (z : ℍ), 0 ≤ s.re → s.re ≤ b → ‖pref L k ν s z‖ ≤ C * Real.exp (C * s.im ^ 2) * Ht z ^ A) ∧
  ∀ z : ℍ, 1 ≤ Ht z ∧ z.im⁻¹ ≤ Ht z ∧ 0 < (-1 / (z : ℂ) / (L : ℂ)).im ∧ (-1 / (z : ℂ) / (L : ℂ)).im ≤ Ht z ∧
    (-1 / (z : ℂ) / (L : ℂ)).im⁻¹ ≤ L * Ht z
def G0 : Prop := ∀ a b : ℝ, ∃ C : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖(Gamma z)⁻¹‖ ≤ C * Real.exp (C * z.im ^ 2)
def HI : Prop := ∀ (X : Type) [MeasurableSpace X] (m : Measure X) (U : Set ℂ) (F : ℂ → X → ℂ), IsOpen U →
  (∀ s ∈ U, AEStronglyMeasurable (F s) m) → (∀ x, DifferentiableOn ℂ (fun s => F s x) U) →
  (∀ s₀ ∈ U, ∃ g : X → ℝ, Integrable g m ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, ‖F s x‖ ≤ g x) →
  DifferentiableOn ℂ (fun s => ∫ x, F s x ∂m) U
def S1 : Prop := ∀ (k N M ν : ℕ) [NeZero N] [NeZero M] (hM : N ∣ M), 4 ∣ M → 3 ≤ k → ∀ (χ : DirichletCharacter ℂ N) f a,
  IsForm k N χ f a → ∀ c : DirichletCharacter ℂ M, ν ≤ 1 → (c * DirichletCharacter.changeLevel hM χ⁻¹) (-1) = (-1) ^ ν →
  ∀ β, IsWt (4 * M ^ 2) β → ∀ s : ℂ, 2 < s.re →
    ∫ z : ℍ, (β z : ℂ) * (f z * conj (th (fun n => (c * DirichletCharacter.changeLevel hM χ⁻¹)⁻¹ (n : ZMod M)) ν z) *
        pref (4 * M ^ 2) k ν s z * Ep c k ν s (-1 / (z : ℂ) / ((4 * M ^ 2 : ℕ) : ℂ))) =
      2 * Gamma (om k ν s - 1) * (4 * π : ℂ) ^ (1 - om k ν s) *
        LSeries (fun n => (c * DirichletCharacter.changeLevel hM χ⁻¹) n * a (n ^ 2)) (s + k - 1)
def E1 : Prop := ∀ c : HeckeCharacter ℚ, IsOfFinOrder c → ∀ M₀ : ℕ, 0 < M₀ → ∃ (M : ℕ) (_ : NeZero M) (c' : DirichletCharacter ℂ M),
  M₀ ∣ M ∧ ∀ v : Pl, ¬ pOf v ∣ M → c' (pOf v : ZMod M) = (localChar c v (unifUnit (Qv v)) : ℂ)
def faceMap_comp_succAbove_castSucc : Prop := (∃ e : Pl ≃ Nat.Primes, ∀ v, (e v : ℕ) = pOf v) ∧
  ∀ (v : Pl) (μ' : (Qv v)ˣ →* ℂˣ), IsUnramifiedChar μ' → ∀ s : ℂ,
    localLFactor μ' s = (1 - (μ' (unifUnit (Qv v)) : ℂ) * (pOf v : ℂ) ^ (-s))⁻¹
def E2a : Prop := ∀ (k N : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), IsEig k N χ a →
  (∀ m n, Nat.Coprime m n → a (m * n) = a m * a n) ∧ ∀ p : ℕ, p.Prime → ∀ α β : ℂ, α + β = a p →
    α * β = χ p * (p : ℂ) ^ (k - 1) → ∀ j, a (p ^ j) = ∑ i ∈ Finset.range (j + 1), α ^ i * β ^ (j - i)
def E2b : Prop := ∀ r X : ℂ, ‖r‖ = 1 → ‖X‖ < 1 →
  HasSum (fun j : ℕ => (∑ i ∈ Finset.range (2 * j + 1), r ^ i) * (r⁻¹ * X) ^ j)
    ((1 - X ^ 2) * ((1 - r * X)⁻¹ * (1 - X)⁻¹ * (1 - r⁻¹ * X)⁻¹))
def E2 : Prop := ∀ (N M : ℕ) [NeZero N] [NeZero M] (hM : N ∣ M) (χ : DirichletCharacter ℂ N) (D : Dat) (a : ℕ → ℂ),
  IsEig D.k N χ a → SatOf N χ a D → ∀ c δ T, admitted D c δ T → (∀ v, v ∈ T ↔ pOf v ∣ M) → ∀ c' : DirichletCharacter ℂ M,
  (∀ v : Pl, ¬ pOf v ∣ M → c' (pOf v : ZMod M) = (localChar c v (unifUnit (Qv v)) : ℂ)) → ∀ s : ℂ, 2 < s.re →
    eul D c T s = DirichletCharacter.LFunction (c' ^ 2) (2 * s) *
      LSeries (fun n => (c' * DirichletCharacter.changeLevel hM χ⁻¹) n * a (n ^ 2)) (s + D.k - 1)
open Classical in

def E3 : Prop := ∀ D c δ S, admitted D c δ S → DifferentiableOn ℂ (eul D c S) (HP 1) ∧
  (∀ T : Finset Pl, S ⊆ T → ∀ s : ℂ, 1 < s.re →
    eul D c S s = (∏ v ∈ T \ S, lf3 (D.ν v) (localChar c v) s) * eul D c T s) ∧
  ∀ v ∉ S, DifferentiableOn ℂ (lf3 (D.ν v) (localChar c v)) (HP 0) ∧
    ∃ C : ℝ, ∀ s : ℂ, 1 / 4 ≤ s.re → ‖lf3 (D.ν v) (localChar c v) s‖ ≤ C
end Ad3.S
end


