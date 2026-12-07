-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:15.030267+00:00
-- url     : https://prove2.me/submissions/4bc83535-c6c8-4bcc-90b5-d73e5ad96c87

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_37.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_DecCyc
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_cb.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_KwAbs
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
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
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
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
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_5d.hex_15.Thm_GroundTheory_LocalField_coe_integerEquivOfVle
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_20.hex_2a.Thm_GroundTheory_LocalField_fixingSubgroupHomeomorph_apply
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_b8.hex_4b.Thm_KStar_TotallyRealRoots_isOpen_princ
import Theorems.hex_6b.hex_83.Thm_KStar_TotallyRealRoots_mem_princ
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_61.hex_15.Thm_P2M_UpperTheory_V_abelian__dvr_finite_d78b2db94687
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_40.hex_60.Thm_UpperTheory_V_CF_kwAbs
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_f2.hex_6a.Thm_UpperTheory_V_Chr_cls_spec
import Theorems.hex_54.hex_af.Thm_UpperTheory_V_Chr_decCyc
import Theorems.hex_bd.hex_bf.Thm_UpperTheory_V_Chr_placesQ
import Theorems.hex_55.hex_73.Thm_UpperTheory_V_HV_congrFacts
import Theorems.hex_05.hex_86.Thm_UpperTheory_V_HV_omT
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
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
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerEquivOfVle
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
private theorem card_ker {N : ℕ} [NeZero N] (p : ℕ) :
    Nat.card (ZMod.unitsMap (Nat.ordCompl_dvd N p)).ker = Nat.totient (ordProj[p] N) := by
  have hM : NeZero (ordCompl[p] N) := ⟨(Nat.ordCompl_pos p (NeZero.ne N)).ne'⟩
  have h1 := (ZMod.unitsMap (Nat.ordCompl_dvd N p)).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective _), Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod N)ˣ), Nat.card_eq_fintype_card (α := (ZMod _)ˣ), ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient] at h1
  have h2 := Nat.totient_mul (coprime_ordProj_ordCompl p N)
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.2 (NeZero.pos _)) (h1.trans h2)
private theorem not_over {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e : q ≠ p) {A : ValuationSubring Ω}
    (hA : A.valuation (p : Ω) < 1) : ¬ A.valuation (q : Ω) < 1 := fun hq' => by
  obtain ⟨a, b, hab⟩ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hp).2 e)
  have h1 : A.valuation ((a : Ω) * (q : Ω) + (b : Ω) * (p : Ω)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((A.valuation_le_one_iff _).2 (intCast_mem A a))) hq'
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((A.valuation_le_one_iff _).2 (intCast_mem A b))) hA
  have h2 : (a : Ω) * (q : Ω) + (b : Ω) * (p : Ω) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Ω) hab
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1
private theorem dvd_pred {M : Type} [CommGroup M] (ψ : G ℚ Ω →* M) (hψ : IsOpen (ψ.ker : Set (G ℚ Ω))) {p l : ℕ}
    (hp : p.Prime) (hl : l.Prime) (hne : p ≠ l) {A : ValuationSubring Ω} (hA : A.valuation (p : Ω) < 1)
    (h : l ∣ Nat.card ((Ine (F := ℚ) A).map ψ)) : l ∣ p - 1 := by
  obtain ⟨N, hN, hfix⟩ := CF.kwAbs Ω ψ.ker hψ (Abelianization.commutator_subset_ker ψ)
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero (ordCompl[p] N) := ⟨(Nat.ordCompl_pos p hN.ne').ne'⟩
  have hle : (Chr.cls ℚ Ω N).ker ≤ ψ.ker := fun g hg => hfix g fun ζ hζ => by
    rw [Chr.cls_spec N g ζ hζ, MonoidHom.mem_ker.1 hg, Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hζ, pow_one]
  haveI : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  haveI : Finite ψ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ψ).toEquiv
  haveI : Finite ((Ine (F := ℚ) A).map ψ) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (Subgroup.map_le_range ψ _))
  haveI := Fact.mk hl
  obtain ⟨⟨_, g, hg, rfl⟩, hx⟩ := exists_prime_orderOf_dvd_card' l h
  have hM : ¬ A.valuation ((ordCompl[p] N : ℕ) : Ω) < 1 := fun h' => by
    obtain ⟨q, hq, hq'⟩ := ((Chr.placesQ Ω).2.1 A _ (NeZero.ne _)).1 h'
    have hq1 := Nat.prime_of_mem_primeFactors hq
    by_cases e : q = p
    · subst e
      exact Nat.not_dvd_ordCompl hp hN.ne' (Nat.dvd_of_mem_primeFactors hq)
    · exact not_over hp hq1 e hA hq'
  have h1 : Chr.cls ℚ Ω N g ∈ (ZMod.unitsMap (Nat.ordCompl_dvd N p)).ker :=
    (DFunLike.congr_fun ((Chr.clsFacts ℚ Ω N).2.1 _ (Nat.ordCompl_dvd N p)) g).trans
      ((Chr.clsFacts ℚ Ω _).2.2.2.2 A hM hg)
  have h2 : Chr.cls ℚ Ω N g ^ Nat.totient (ordProj[p] N) = 1 := by
    rw [← card_ker p]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h1⟩ : (ZMod.unitsMap (Nat.ordCompl_dvd N p)).ker)))
  have h3 : ψ g ^ Nat.totient (ordProj[p] N) = 1 := by
    rw [← map_pow] at h2 ⊢
    exact hle h2
  have h4 : l ∣ Nat.totient (ordProj[p] N) := by
    rw [← hx]
    exact orderOf_dvd_of_pow_eq_one (Subtype.ext h3)
  rcases Nat.eq_zero_or_pos (N.factorization p) with e | e
  · rw [e, pow_zero, Nat.totient_one] at h4
    exact absurd (Nat.dvd_one.1 h4) hl.ne_one
  · rw [Nat.totient_prime_pow hp e] at h4
    exact (hl.dvd_mul.1 h4).resolve_left fun h5 => hne ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h5)).symm
section
variable {O : Type} [CommRing O] {I : Ideal O} {γ δ : G ℚ Ω →* Oˣ}
private theorem OK.of_ker (h : IsOpen (γ.ker : Set (G ℚ Ω))) : OK I γ :=
  Subgroup.isOpen_mono (fun g hg => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one]) h
private theorem OK.mul (h : OK I γ) (h' : OK I δ) : OK I (γ * δ) :=
  Subgroup.isOpen_mono (H₁ := _ ⊓ _) (fun g hg => by
    have h1 := MonoidHom.mem_ker.1 hg.1
    have h2 := MonoidHom.mem_ker.1 hg.2
    rw [MonoidHom.comp_apply] at h1 h2
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul, h1, h2, one_mul]) (IsOpen.inter h h')
private theorem OK.zpow (h : OK I γ) (n : ℤ) : OK I (γ ^ n) :=
  Subgroup.isOpen_mono (fun g hg => by
    have h1 := MonoidHom.mem_ker.1 hg
    rw [MonoidHom.comp_apply] at h1
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.zpow_apply, map_zpow, h1, one_zpow]) h
private theorem OK.inv (h : OK I γ) : OK I γ⁻¹ := zpow_neg_one γ ▸ h.zpow (-1)
private theorem lc_of_ker {M : Type} [Monoid M] (f : G ℚ Ω →* M) (h : IsOpen (f.ker : Set (G ℚ Ω))) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  refine fun x => ⟨(fun y => x⁻¹ * y) ⁻¹' f.ker, h.preimage (continuous_const_mul _), by simp, fun y hy => ?_⟩
  have h1 : f (x⁻¹ * y) = 1 := hy
  rw [← mul_inv_cancel_left x y, map_mul, h1, mul_one]
private theorem OK.lc (h : OK I γ) : IsLocallyConstant fun g => Ideal.Quotient.mk I (γ g : O) :=
  (lc_of_ker _ h).comp Units.val
end
private theorem OK.chi {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {I : Ideal O} (h : (l : O) ∈ I) (n : ℕ) :
    OK (I ^ n) (chiO ℚ Ω l O) := by
  refine Subgroup.isOpen_mono (H₁ := (KStar.TotallyRealRoots.princ l n).comap (cycZ ℚ Ω l)) (fun g hg => ?_)
    ((KStar.TotallyRealRoots.isOpen_princ n).preimage (continuous_cycZ ℚ Ω l))
  obtain ⟨y, hy⟩ := KStar.TotallyRealRoots.mem_princ.1 (Subgroup.mem_comap.1 hg)
  refine Units.ext (Ideal.Quotient.eq.2 ?_ : Ideal.Quotient.mk (I ^ n) (algebraMap ℤ_[l] O (cycZ ℚ Ω l g : ℤ_[l]ˣ)) =
    Ideal.Quotient.mk (I ^ n) 1)
  rw [← map_one (algebraMap ℤ_[l] O), ← map_sub, hy, map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h n)
variable {l : ℕ} [Fact l.Prime] {c : Coef l}
omit [IsAlgClosure ℚ Ω] in
private theorem bar_eq (γ : G ℚ Ω →* c.Oˣ) (g : G ℚ Ω) : residue c.O (γ g : c.O) = rd c (γ g) := rfl
private theorem eq_of_rd {x y : c.Oˣ} {m : ℕ} (hm : ¬ l ∣ m) (hx : x ^ m = 1) (hy : y ^ m = 1) (h : rd c x = rd c y) : x = y :=
  (congrFacts (AlgebraicClosure ℚ) l c).2.2.2.1 x y m hm hx hy (Ideal.Quotient.eq.1 (congrArg Units.val h))
variable {D : Raw Ω c}
private theorem ap_al (g : G ℚ Ω) : D.al g = chiO ℚ Ω l c.O g * (D.om g)⁻¹ * D.ξ g := rfl
private theorem ap_Psi (g : G ℚ Ω) : D.Psi g = chiO ℚ Ω l c.O g ^ D.e * D.ψ g := by
  rw [← zpow_natCast]; rfl
private theorem ap_th (g : G ℚ Ω) : D.th g = D.al g * D.Psi g := rfl
private theorem ap_be (g : G ℚ Ω) : D.be g = D.Psi g * (D.al g)⁻¹ := rfl
private theorem ps_one {g : G ℚ Ω} (h1 : D.al g = 1) (h2 : D.Psi g = 1) (i : Fin 4) : D.ps i g = 1 := by
  fin_cases i
  · exact (ap_th g).trans (by rw [h1, h2, mul_one])
  · exact h2
  · exact h1
  · rfl
private theorem rbar_iff {g g' : G ℚ Ω} : D.rbar g = D.rbar g' ↔ ∀ i, rd c (D.ps i g) = rd c (D.ps i g') := by
  refine ⟨fun h i => Units.ext ?_, fun h => ?_⟩
  · simpa [Raw.rbar, Raw.r0, diagRep, bar_eq] using congrFun (congrFun h i) i
  · ext i j
    by_cases e : i = j
    · subst e
      simpa [Raw.rbar, Raw.r0, diagRep, bar_eq] using congrArg Units.val (h i)
    · simp [Raw.rbar, Raw.r0, diagRep, e]
private theorem isOm (h : D.Good) : IsOmT c D.om := ⟨h.om_pow, fun g => Ideal.Quotient.eq.1 (h.om_bar g)⟩
private theorem rd_om (h : D.Good) (g : G ℚ Ω) : rd c (D.om g) = rd c (chiO ℚ Ω l c.O g) := Units.ext (h.om_bar g)
private theorem rd_al (h : D.Good) (g : G ℚ Ω) : rd c (D.al g) = rd c (D.ξ g) := by
  rw [ap_al, map_mul, map_mul, map_inv, rd_om h, mul_inv_cancel, one_mul]
private theorem chi_one {A : ValuationSubring Ω} (hA : ¬ A.valuation (l : Ω) < 1) {g : G ℚ Ω} (hg : g ∈ Ine (F := ℚ) A) :
    chiO ℚ Ω l c.O g = 1 := by
  have h1 : cycZ ℚ Ω l g = 1 := (places ℚ Ω l A).2.2.2 hA hg
  rw [chiO, MonoidHom.comp_apply, h1, map_one]
private theorem om_one (h : D.Good) {A : ValuationSubring Ω} (hA : ¬ A.valuation (l : Ω) < 1) {g : G ℚ Ω}
    (hg : g ∈ Ine (F := ℚ) A) : D.om g = 1 := ((omT Ω l c).2 _ (isOm h)).2.2.2.2.2.1 A hA hg
private theorem al_ine (h : D.Good) {A : ValuationSubring Ω} (hA : ¬ A.valuation (l : Ω) < 1) {g : G ℚ Ω}
    (hg : g ∈ Ine (F := ℚ) A) : D.al g = D.ξ g ∧ D.Psi g = D.ψ g := by
  rw [ap_al, ap_Psi, chi_one hA hg, om_one h hA hg]
  simp
private theorem l_mem_max (c : Coef l) : (l : c.O) ∈ maximalIdeal c.O := by
  obtain ⟨-, -, -, -, -, h0, -, hval, -⟩ := dvrFacts l c.O
  rwa [hval, Ne, IsDiscreteValuationRing.addVal_eq_zero_iff] at h0
private theorem sb_facts (h : D.Good) {p : ℕ} (hp : p ∈ D.Sb) :
    p.Prime ∧ p ≠ l ∧ l ∣ p - 1 ∧ D.Gp p ≤ D.om.ker := by
  have hl : l.Prime := Fact.out
  obtain ⟨h1, h2, h3⟩ : p ∈ D.S ∧ p ≠ l ∧ l ∣ Nat.card ((D.Ip p).map D.ψ) := by
    classical
    simpa only [Raw.Sb, Finset.mem_filter] using hp
  have hpp := h.S_prime p h1
  have hA := h.pl_over p hpp
  have h4 := dvd_pred D.ψ h.psi_open hpp hl h2 hA h3
  refine ⟨hpp, h2, h4, ?_⟩
  obtain ⟨-, -, γ, -, hγ, hc⟩ := Chr.decCyc Ω p _ hpp hA
  refine hγ.trans (Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.2 ?_) fun g hg => ?_)
    (Subgroup.isClosed_of_isOpen _ ((omT Ω l c).2 _ (isOm h)).2.2.2.1))
  · have hnd : ¬ l ∣ l - 1 := fun h => by have := hl.two_le; have := Nat.le_of_dvd (by omega) h; omega
    refine eq_of_rd hnd (DFunLike.congr_fun h.om_pow γ) (one_pow _) ((rd_om h γ).trans (Units.ext ?_))
    refine (Ideal.Quotient.eq.2 ?_ : residue c.O (algebraMap ℤ_[l] c.O (cycZ ℚ Ω l γ : ℤ_[l]ˣ)) = residue c.O 1)
    obtain ⟨k, hk⟩ := h4
    have h5 : p = l * k + 1 := by have := hpp.pos; omega
    rw [hc l h2.symm, map_natCast, h5]
    push_cast
    rw [add_sub_cancel_right]
    exact Ideal.mul_mem_right _ _ (l_mem_max c)
  · exact om_one h (not_over hpp hl h2.symm hA) hg
private theorem unrT (h : D.Good) (i : Fin 4) : D.UnrT (D.ps i) 1 := by
  intro A hA g hg hr
  have hl : ¬ A.valuation (l : Ω) < 1 := hA l (Finset.mem_insert_self _ _)
  obtain ⟨e1, e2⟩ := al_ine h hl hg
  have hr' := rbar_iff.1 (hr.trans (map_one _).symm)
  have r1 : rd c (D.ψ g) = rd c 1 := by rw [← e2, ← map_one D.Psi]; exact hr' 1
  have r2 : rd c (D.ξ g) = rd c 1 := by rw [← e1, ← map_one D.al]; exact hr' 2
  refine ps_one (e1.trans ?_) (e2.trans ?_) i
  · obtain ⟨m, hm, hx⟩ := h.xi_ord
    exact eq_of_rd ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hm) (DFunLike.congr_fun hx g) (one_pow _) r2
  · by_cases hS : Raw.Away D.S A
    · exact h.psi_unr A hS hg
    · obtain ⟨q, hq, hqA⟩ : ∃ q ∈ D.S, A.valuation (q : Ω) < 1 := by
        by_contra hn
        exact hS fun q hq hqA => hn ⟨q, hq, hqA⟩
      have hqp := h.S_prime q hq
      have hnd : ¬ l ∣ Nat.card ((D.Ip q).map D.ψ) := fun hd => by
        classical
        refine hA q (Finset.mem_insert_of_mem ?_) hqA
        simp only [Raw.Sb, Finset.mem_filter]
        exact ⟨hq, fun e => hl (e ▸ hqA), hd⟩
      obtain ⟨u, -, hu⟩ := (Chr.placesQ Ω).2.2 q A _ hqp hqA (h.pl_over q hqp)
      have h1 : D.ψ g ∈ (D.Ip q).map D.ψ := ⟨_, hu g hg, by rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]⟩
      exact eq_of_rd hnd (congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h1⟩ : (D.Ip q).map D.ψ)))) (one_pow _) r1
private theorem ps_wt (h : D.Good) (i : Fin 4) {s : G ℚ Ω} (hs : s ∈ D.Ip l ⊓ D.ψ.ker ⊓ D.om.ker) :
    D.ps i s = chiO ℚ Ω l c.O s ^ D.wts4 i := by
  have h1 : D.ψ s = 1 := hs.1.2
  have h2 : D.om s = 1 := hs.2
  have h3 : D.ξ s = 1 := h.xi_unrT l (Finset.mem_insert_self _ _) hs.1.1
  have e1 : D.al s = chiO ℚ Ω l c.O s := by rw [ap_al, h2, h3, inv_one, mul_one, mul_one]
  have e2 : D.Psi s = chiO ℚ Ω l c.O s ^ D.e := by rw [ap_Psi, h1, mul_one]
  fin_cases i
  · exact (ap_th s).trans (by rw [e1, e2]; exact (pow_succ' _ _).symm)
  · exact e2
  · exact e1.trans (pow_one _).symm
  · exact (pow_zero _).symm
private theorem ps_ok (h : D.Good) (n : ℕ) (i : Fin 4) : OK (maximalIdeal c.O ^ n) (D.ps i) := by
  have h1 : OK (maximalIdeal c.O ^ n) (chiO ℚ Ω l c.O) := OK.chi (l_mem_max c) n
  have h2 : OK (maximalIdeal c.O ^ n) D.al :=
    (h1.mul (OK.of_ker ((omT Ω l c).2 _ (isOm h)).2.2.2.1).inv).mul (OK.of_ker h.xi_open)
  have h3 : OK (maximalIdeal c.O ^ n) D.Psi := (h1.zpow _).mul (OK.of_ker h.psi_open)
  fin_cases i
  · exact h2.mul h3
  · exact h3
  · exact h2
  · exact OK.of_ker (by
      show IsOpen (((1 : G ℚ Ω →* c.Oˣ).ker : Subgroup _) : Set (G ℚ Ω))
      rw [MonoidHom.ker_one]; exact isOpen_univ)
private theorem rbar_open (h : D.Good) : IsOpen (D.rbar.ker : Set (G ℚ Ω)) := by
  have h1 : ∀ i, OK (maximalIdeal c.O) (D.ps i) := fun i => pow_one (maximalIdeal c.O) ▸ ps_ok h 1 i
  have e : (D.rbar.ker : Set (G ℚ Ω)) = ⋂ i, (((rd c).comp (D.ps i)).ker : Set (G ℚ Ω)) := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, MonoidHom.comp_apply]
    rw [← map_one D.rbar, rbar_iff]
    simp only [map_one]
  rw [e]
  exact isOpen_iInter_of_finite h1
private theorem rbar_ph (h : D.Good) : D.rbar D.ph = D.rbar (D.sg l) := by
  have hl : l.Prime := Fact.out
  haveI : CharZero c.O := charZero_of_injective_algebraMap (dvrFacts l c.O).1
  haveI : Finite (ResidueField c.O) := (abelian₂.dvr_finite l c.O).2.1
  letI := Fintype.ofFinite (ResidueField c.O)
  haveI : CharP (ResidueField c.O) l := (CharP.charP_iff_prime_eq_zero hl).2 (by
    rw [← map_natCast (residue c.O), residue_eq_zero_iff]; exact l_mem_max c)
  obtain ⟨f, -, hf⟩ := FiniteField.card (ResidueField c.O) l
  have h1 := h.ph_lim.eventually (((lc_of_ker _ (rbar_open h)).isOpen_fiber (D.rbar D.ph)).mem_nhds rfl)
  obtain ⟨n, hn, hn'⟩ := (h1.and (Filter.eventually_ge_atTop (f : ℕ))).exists
  refine hn.symm.trans (rbar_iff.2 fun i => Units.ext ?_)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial f.pos hn'
  rw [map_pow, map_pow, Units.val_pow_eq_pow_val, hk, pow_mul, ← hf, FiniteField.pow_card_pow]
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → (∀ p ∈ D.Sb, p.Prime ∧ p ≠ l ∧ l ∣ p - 1 ∧ ∀ g ∈ D.Gp p, Raw.bar D.om g = 1) ∧ (∀ v ∈ D.T, D.sg v ∈ D.Gp v ∧ Raw.bar D.om (D.sg v) = 1 ∧ ∀ i j, lamW i ≠ lamW j → Raw.bar (D.ps i) (D.sg v) ≠ Raw.bar (D.ps j) (D.sg v)) ∧ (∀ i, D.UnrT (D.ps i) 1) ∧ (∀ i, ∀ s ∈ D.Ip l ⊓ D.ψ.ker ⊓ D.om.ker, D.ps i s = chiO ℚ Ω l c.O s ^ D.wts4 i) ∧ (∀ p ∈ D.Sb, ∀ s ∈ D.Ip p, D.al s = 1 ∧ D.Psi s = D.ψ s ∧ D.th s = D.ψ s) ∧ (∀ i, D.ps i * D.ps i.rev = D.th) ∧ Function.Injective (fun i => (D.ps i D.s0 : c.O)) ∧ (D.al D.cc = -1 ∧ D.be D.cc = -1 ∧ D.th D.cc = -1) ∧ D.ph ∈ D.Gp l ∧ D.rbar D.ph = D.rbar (D.sg l) ∧ (∀ i, AdicCont (maximalIdeal c.O) fun g => (D.ps i g : c.O)) ∧ IsOpen (D.rbar.ker : Set (G ℚ Ω)) ∧ IsOpen (D.om.ker : Set (G ℚ Ω)) ∧ (∀ i A, Raw.Away D.S A → Ine (F := ℚ) A ≤ (D.ps i).ker) := by
  intro Ω _ _ _ l hl c D h
  have hT : l ∈ D.T := Finset.mem_insert_self _ _
  obtain ⟨-, -, -, o4, o5, -⟩ := (omT Ω l c).2 _ (isOm h)
  have hsb : ∀ p ∈ D.Sb, ∀ g ∈ D.Gp p, Raw.bar D.om g = 1 := fun p hp g hg => by
    have h1 : D.om g = 1 := (sb_facts h hp).2.2.2 hg
    rw [Raw.bar, h1, Units.val_one, map_one]
  refine ⟨fun p hp => ⟨(sb_facts h hp).1, (sb_facts h hp).2.1, (sb_facts h hp).2.2.1, hsb p hp⟩,
    fun v hv => ⟨(h.sg_frob v hv).1, ?_, fun i j hij e => ?_⟩, unrT h, fun i s hs => ps_wt h i hs, fun p hp s hs => ?_,
    fun i => ?_, fun i j e => ?_, ?_, ?_, rbar_ph h, fun i n => (ps_ok h n i).lc, rbar_open h, o4, fun i A hA g hg => ?_⟩
  · rcases Finset.mem_insert.1 hv with rfl | hv'
    · rw [h.om_bar, Raw.bar, chiO, MonoidHom.comp_apply, h.sg_cyc, map_one, Units.val_one, map_one]
    · exact hsb v hv' _ (h.sg_frob v hv).1
  · have e' : rd c (D.ps i (D.sg v)) = rd c (D.ps j (D.sg v)) := Units.ext e
    have hD : ∀ k : ℤ, rd c (D.ξ (D.sg v)) * rd c (D.Psi (D.sg v)) ^ k ≠ 1 := fun k hk => h.condD v hv k (by
      rw [← map_zpow, ← map_mul] at hk
      exact congrArg Units.val hk)
    have p0 : rd c (D.ps 0 (D.sg v)) = rd c (D.ξ (D.sg v)) * rd c (D.Psi (D.sg v)) := by
      rw [← rd_al h, ← map_mul]; rfl
    have p1 : rd c (D.ps 1 (D.sg v)) = rd c (D.Psi (D.sg v)) := rfl
    have p2 : rd c (D.ps 2 (D.sg v)) = rd c (D.ξ (D.sg v)) := rd_al h _
    have p3 : rd c (D.ps 3 (D.sg v)) = 1 := map_one _
    have n01 : rd c (D.ps 0 (D.sg v)) ≠ rd c (D.ps 1 (D.sg v)) := fun x => hD 0 (by
      rw [p0, p1, mul_eq_right] at x; rw [x, zpow_zero, mul_one])
    have n03 : rd c (D.ps 0 (D.sg v)) ≠ rd c (D.ps 3 (D.sg v)) := fun x => hD 1 (by
      rw [p0, p3] at x; rw [zpow_one, x])
    have n21 : rd c (D.ps 2 (D.sg v)) ≠ rd c (D.ps 1 (D.sg v)) := fun x => hD (-1) (by
      rw [p2, p1] at x; rw [x, zpow_neg_one, mul_inv_cancel])
    have n23 : rd c (D.ps 2 (D.sg v)) ≠ rd c (D.ps 3 (D.sg v)) := fun x => hD 0 (by
      rw [p2, p3] at x; rw [x, zpow_zero, mul_one])
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl | exact n01 e' | exact n01 e'.symm | exact n03 e' | exact n03 e'.symm
      | exact n21 e' | exact n21 e'.symm | exact n23 e' | exact n23 e'.symm
  · obtain ⟨hpp, hne, -⟩ := sb_facts h hp
    obtain ⟨e1, e2⟩ := al_ine h (not_over hpp hl.out hne.symm (h.pl_over p hpp)) hs
    have e3 : D.al s = 1 := e1.trans (h.xi_unrT p (Finset.mem_insert_of_mem hp) hs)
    exact ⟨e3, e2, by rw [ap_th, e3, e2, one_mul]⟩
  · fin_cases i
    · exact mul_one _
    · exact mul_comm _ _
    · rfl
    · exact one_mul _
  · have e' : D.ps i D.s0 = D.ps j D.s0 := Units.ext e
    rw [ps_wt h i h.decompSigma_mem, ps_wt h j h.decompSigma_mem] at e'
    have hinj : Function.Injective (Units.map (algebraMap ℤ_[l] c.O).toMonoidHom) :=
      Units.map_injective (dvrFacts l c.O).1
    have h1 : ¬ IsOfFinOrder (chiO ℚ Ω l c.O D.s0) := fun x => h.decompSigma_ord (by
      rw [← orderOf_pos_iff, ← orderOf_injective _ hinj, orderOf_pos_iff]; exact x)
    have h2 := injective_pow_iff_not_isOfFinOrder.2 h1 e'
    have h3 := h.two_le
    fin_cases i <;> fin_cases j <;> simp [Raw.wts4] at h2 ⊢ <;> omega
  · have h1 : cycZ ℚ Ω l D.cc = -1 := IsConjOm.cyc (E := ℚ) (show IsConjOm D.cc.toRingEquiv from h.isCC)
    have h2 : chiO ℚ Ω l c.O D.cc = -1 := by
      ext
      simp [chiO, h1]
    have h3 : D.al D.cc = -1 := by rw [ap_al, h2, o5 _ h.isCC h.l_odd, h.xi_odd, mul_inv_cancel, one_mul]
    exact ⟨h3, by rw [ap_be, h3, h.Psi_even, one_mul, inv_neg_one], by rw [ap_th, h3, h.Psi_even, mul_one]⟩
  · exact (isClosed_Dec (F := ℚ) (D.pl l)).mem_of_tendsto h.ph_lim
      (Filter.Eventually.of_forall fun n => pow_mem (h.sg_frob l hT).1 _)
  · obtain ⟨e1, e2⟩ := al_ine h (hA l h.l_mem) hg
    exact ps_one (e1.trans (h.xi_unr A hA hg)) (e2.trans (h.psi_unr A hA hg)) i
end UpperTheory.V.GradeZeroInterpolatingElement
