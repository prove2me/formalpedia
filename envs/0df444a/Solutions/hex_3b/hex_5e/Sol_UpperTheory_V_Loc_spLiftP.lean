-- Prove2me | solution 1 for UpperTheory.V.Loc.spLiftP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:18.426982+00:00
-- url     : https://prove2.me/submissions/93587582-794e-40cc-8445-f6d379f48897

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_94.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CommOfIntegral
import Definitions.hex_c2.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpLiftP
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9a.hex_7c.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_isUnit_one_add
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_CycInertial_core
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_PadicCocycleLift_IsCocycleThree_sub
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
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
import Theorems.hex_8b.hex_52.Thm_GroundTheory_Global_IdeleGroup_diagonal_injective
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
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_a8.hex_38.Thm_UpperTheory_V_GradeZeroInterpolatingElement_abP
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_GradeZeroInterpolatingElement_facts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
namespace UpperTheory.V.Loc.RankFourLocalLifting
open IsNilpotent
section Exp
variable {B B' H : Type} [CommRing B] [Algebra ℚ B] [CommRing B'] [Algebra ℚ B']
private theorem exp_two {a : B} (ha : IsNilpotent a) : ∃ c, exp a = 1 + a + a ^ 2 * c := by
  obtain ⟨k, hk⟩ := ha
  have h2 : a ^ (k + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  refine ⟨∑ i ∈ Finset.range k, (((i + 2).factorial : ℚ)⁻¹ • a ^ i), ?_⟩
  rw [exp_eq_sum h2, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  have : ∀ i ∈ Finset.range k, (((i + 1 + 1).factorial : ℚ)⁻¹ • a ^ (i + 1 + 1)) =
      a ^ 2 * (((i + 2).factorial : ℚ)⁻¹ • a ^ i) := fun i _ => by
    rw [mul_smul_comm, ← pow_add, add_comm 2 i]
  rw [Finset.sum_congr rfl this]
  simp
  ring
private theorem exp_inj {a b : B} (ha : IsNilpotent a) (hb : IsNilpotent b) (h : exp a = exp b) : a = b := by
  have hn : IsNilpotent (a + -b) := (Commute.all _ _).isNilpotent_add ha hb.neg
  have h1 : exp (a + -b) = 1 := by
    rw [exp_add_of_commute (Commute.all _ _) ha hb.neg, h, exp_mul_exp_neg_self hb]
  obtain ⟨c, hc⟩ := exp_two hn
  have hu : IsUnit (1 + (a + -b) * c) := ((Commute.all _ _).isNilpotent_mul_right hn).isUnit_one_add
  have h2 : (1 + (a + -b) * c) * (a + -b) = 0 := by linear_combination h1 - hc
  have := (hu.mul_right_eq_zero).1 h2
  linear_combination this
private theorem nil_of {m : Ideal B} {n : ℕ} (hm : m ^ n = ⊥) {a : B} (ha : a ∈ m) : a ^ n = 0 := by
  have := Ideal.pow_mem_pow ha n
  rwa [hm] at this
variable [TopologicalSpace H] [TopologicalSpace B] [IsTopologicalRing B] [TopologicalSpace B'] [IsTopologicalRing B']
private theorem exp_cont {m : Ideal B} {n : ℕ} (hm : m ^ n = ⊥) {y : H → B} (hy : Continuous y)
    (h : ∀ g, y g ∈ m) : Continuous fun g => exp (y g) := by
  simp only [fun g => exp_eq_sum (nil_of hm (h g)), Algebra.smul_def]
  fun_prop
private theorem log_ex {m : Ideal B} {n : ℕ} (hm : m ^ n = ⊥) {u : H → B} (hu : Continuous u)
    (h : ∀ g, u g - 1 ∈ m) : ∃ y : H → B, Continuous y ∧ (∀ g, y g ∈ m) ∧ ∀ g, exp (y g) = u g := by
  have key : ∀ k : ℕ, ∃ y : H → B, Continuous y ∧ (∀ g, y g ∈ m) ∧ ∀ g, u g * exp (-y g) - 1 ∈ m ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, continuous_const, fun _ => m.zero_mem, fun g => by simpa using h g⟩
    | succ k ih =>
      obtain ⟨y, hy, h1, h2⟩ := ih
      have h3 : ∀ g, u g * exp (-y g) - 1 ∈ m := fun g => Ideal.pow_le_self (Nat.succ_ne_zero k) (h2 g)
      refine ⟨fun g => y g + (u g * exp (-y g) - 1), hy.add ((hu.mul (exp_cont hm hy.neg fun g => m.neg_mem (h1 g))).sub
        continuous_const), fun g => m.add_mem (h1 g) (h3 g), fun g => ?_⟩
      have hw : IsNilpotent (-(u g * exp (-y g) - 1)) := ⟨n, nil_of hm (m.neg_mem (h3 g))⟩
      obtain ⟨c, hc⟩ := exp_two hw
      rw [neg_add, exp_add_of_commute (Commute.all _ _) ⟨n, nil_of hm (m.neg_mem (h1 g))⟩ hw, hc, ← mul_assoc]
      have h4 := Ideal.mul_mem_mul (h2 g) (h3 g)
      rw [← _root_.pow_succ] at h4
      convert Ideal.mul_mem_right (c * (u g * exp (-y g)) - 1) _ h4 using 1
      ring
  obtain ⟨y, hy, h1, h2⟩ := key n
  refine ⟨y, hy, h1, fun g => ?_⟩
  have h3 := h2 g
  rw [_root_.pow_succ, hm, Ideal.bot_mul, Ideal.mem_bot] at h3
  have h4 := exp_neg_mul_exp_self (⟨n, nil_of hm (h1 g)⟩ : IsNilpotent (y g))
  linear_combination u g * h4 - exp (y g) * h3
private theorem liftChar [Group H] {m : Ideal B} {n : ℕ} (hm : m ^ n = ⊥) {m' : Ideal B'} {n' : ℕ}
    (hm' : m' ^ n' = ⊥) (p : B →+* B') (s : B' →+ B) (hs : Continuous s) (hps : ∀ x, p (s x) = x)
    (hsm : ∀ x ∈ m', s x ∈ m) (u : H →* B') (hu : Continuous u) (h : ∀ g, u g - 1 ∈ m') :
    ∃ f : H →* B, Continuous f ∧ (∀ g, p (f g) = u g) ∧ ∀ g, u g = 1 → f g = 1 := by
  obtain ⟨y, hy, h1, h2⟩ := log_ex hm' hu h
  have n1 : ∀ g, IsNilpotent (y g) := fun g => ⟨n', nil_of hm' (h1 g)⟩
  have n2 : ∀ g, IsNilpotent (s (y g)) := fun g => ⟨n, nil_of hm (hsm _ (h1 g))⟩
  have h0 : ∀ g, u g = 1 → exp (s (y g)) = 1 := fun g hg => by
    rw [exp_inj (n1 g) IsNilpotent.zero (by rw [h2, hg, exp_zero]), map_zero, exp_zero]
  refine ⟨⟨⟨fun g => exp (s (y g)), h0 1 (map_one u)⟩, fun a b => ?_⟩, exp_cont hm (hs.comp hy) fun g => hsm _ (h1 g),
    fun g => ?_, h0⟩
  · show exp (s (y (a * b))) = exp (s (y a)) * exp (s (y b))
    rw [exp_inj (n1 (a * b)) ((Commute.all _ _).isNilpotent_add (n1 a) (n1 b))
      (by rw [exp_add_of_commute (Commute.all _ _) (n1 a) (n1 b), h2, h2, h2, map_mul]), map_add,
      exp_add_of_commute (Commute.all _ _) (n2 a) (n2 b)]
  · show p (exp (s (y g))) = u g
    rw [map_exp (n2 g), hps, h2]
end Exp
section Mat
variable {R R' E : Type} [CommRing R] [CommRing R'] [Field E]
private theorem adj_mul (X Y : M4 R) : adj (X * Y) = adj Y * adj X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj_apply, sgn, Fin.rev, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private theorem adj_adj (X : M4 R) : adj (adj X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj_apply, sgn, Fin.rev]
private theorem adj_add (X Y : M4 R) : adj (X + Y) = adj X + adj Y := by
  ext i j
  simp [adj_apply, mul_add]
private theorem adj_sub (X Y : M4 R) : adj (X - Y) = adj X - adj Y := by
  ext i j
  simp [adj_apply, mul_sub]
private theorem adj_smul (a : R) (X : M4 R) : adj (a • X) = a • adj X := by
  ext i j
  simp only [adj_apply, Matrix.smul_apply]
  rw [smul_comm]
private theorem adj_diag (d : Fin 4 → R) : adj (Matrix.diagonal d) = Matrix.diagonal fun i => d i.rev := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj_apply, sgn, Fin.rev, Matrix.diagonal_apply]
private theorem adj_one : adj (1 : M4 R) = 1 := adj_diag _
private theorem adj_map (f : R →+* R') (X : M4 R) : adj (X.map f) = (adj X).map f := by
  ext i j
  simp [adj_apply]
variable [Algebra E R] (π : R →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a)
include hπ in
private theorem unit_of {a : R} (ha : π a ≠ 0) : IsUnit a := by
  have h1 := hπ (a - algebraMap E R (π a)) (by simp)
  have h2 := h1.isUnit_add_right_of_commute ((IsUnit.mk0 _ ha).map (algebraMap E R)) (Commute.all _ _)
  simpa using h2
include hπ in
private theorem unit_mat {M : M4 R} (h : (M.map (π : R →+* E)).det ≠ 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine unit_of π hπ ?_
  rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
include hπ in
private theorem diagX (X : M4 R) (c : Fin 4 → E) (hc : Function.Injective c)
    (hX : X.map (π : R →+* E) = Matrix.diagonal c) :
    ∃ (u : M4 R) (t : Fin 4 → R), u.map (π : R →+* E) = 1 ∧ X * u = u * Matrix.diagonal t ∧ ∀ i, π (t i) = c i := by
  have hP : X.charpoly.map (π : R →+* E) = ∏ j, (Polynomial.X - Polynomial.C (c j)) := by
    rw [← Matrix.charpoly_map, hX, Matrix.charpoly_diagonal]
  have hne : ∀ i, ∏ j ∈ Finset.univ.erase i, (c i - c j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => (Finset.mem_erase.1 hj).1 (hc h).symm
  have hev : ∀ (P : Polynomial R) (x : E), π (Polynomial.aeval (algebraMap E R x) P) =
      (P.map (π : R →+* E)).eval x := fun P x => by
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := P) (π : R →+* E) (algebraMap E R x)
    simpa using this.symm
  have hr : ∀ i, ∃ t : R, π t = c i ∧ X.charpoly.eval t = 0 := fun i => by
    obtain ⟨t, ⟨h1, h2⟩, -⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (x := algebraMap E R (c i))
      (P := X.charpoly) (hπ _ (by
        rw [hev, hP, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))) (unit_of π hπ (by
        rw [hev, ← Polynomial.derivative_map, hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simpa [Polynomial.eval_prod] using hne i))
    refine ⟨t, ?_, by simpa using h2⟩
    have := (h1.map π).eq_zero
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
    exact this.symm
  choose t ht1 ht2 using hr
  refine ⟨Matrix.of fun a i => algebraMap E R (∏ j ∈ Finset.univ.erase i, (c i - c j))⁻¹ *
    (Matrix.scalar (Fin 4) (t i) - X).adjugate a i, t, ?_, ?_, ht1⟩
  · ext a i
    have h1 : ((Matrix.scalar (Fin 4) (t i) - X).adjugate).map (π : R →+* E) =
        (Matrix.diagonal fun j => c i - c j).adjugate := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hX,
        Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), Matrix.diagonal_sub]
      simp [ht1]
    have h2 := congrFun (congrFun h1 a) i
    rw [Matrix.adjugate_diagonal] at h2
    simp only [Matrix.map_apply, Matrix.of_apply, map_mul, RingHom.coe_coe, AlgHom.commutes] at h2 ⊢
    rw [h2]
    by_cases h : a = i
    · subst h
      simpa using inv_mul_cancel₀ (hne a)
    · simp [h]
  · ext a i
    have h1 := Matrix.mul_adjugate (Matrix.scalar (Fin 4) (t i) - X)
    rw [← Matrix.eval_charpoly, ht2, zero_smul, sub_mul, sub_eq_zero] at h1
    have h2 := congrFun (congrFun h1 a) i
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_apply] at h2
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_left_comm (X a _), ← Finset.mul_sum]
    rw [← Matrix.scalar_apply] at h2
    rw [← h2]
    ring
include hπ in
private theorem diagAll [Infinite E] {H : Type} [Group H] (χ : Fin 4 → H →* E) (θ : H → E)
    (hθ : ∀ g i, χ i.rev g * χ i g = θ g) (hχ : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) (r : H →* M4 R)
    (hc : ∀ g h, r g * r h = r h * r g) (hr : ∀ g, (r g).map (π : R →+* E) = Matrix.diagonal fun i => χ i g)
    (hG : ∀ g, IsGSp (algebraMap E R (θ g)) (r g)) :
    ∃ u : M4 R, u.map (π : R →+* E) = 1 ∧ IsGSp 1 u ∧ ∀ g, ∃ d, r g * u = u * Matrix.diagonal d := by
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := E) (M := H →₀ E)
    (fun ij : {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2} =>
      Finsupp.linearCombination E (fun g => χ ij.1.1 g) - Finsupp.linearCombination E (fun g => χ ij.1.2 g))
    (fun ij => by
      obtain ⟨g, hg⟩ := hχ _ _ ij.2
      exact ⟨Finsupp.single g 1, by simpa [sub_ne_zero] using hg⟩)
  obtain ⟨u, t, hu, hX, ht⟩ := diagX π hπ (Finsupp.linearCombination E (fun g => r g) x)
    (fun i => Finsupp.linearCombination E (fun g => χ i g) x)
    (fun i j h => by
      by_contra hij
      exact hx ⟨(i, j), hij⟩ (sub_eq_zero.2 h))
    (by
      clear hx
      ext i j
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, ← Matrix.diagonal_add, Matrix.add_apply, Matrix.map_apply] at ha hb ⊢
        rw [ha, hb]
      | single g a =>
        have := congrFun (congrFun (hr g) i) j
        simp only [Matrix.map_apply, RingHom.coe_coe, Finsupp.linearCombination_single, Matrix.smul_apply,
          map_smul] at this ⊢
        rw [this]
        by_cases h : i = j <;> simp [Matrix.diagonal_apply, h])
  have hXc : ∀ (y : H →₀ E) g, r g * Finsupp.linearCombination E (fun g => r g) y =
      Finsupp.linearCombination E (fun g => r g) y * r g := fun y g => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
    | single g a => simp [hc]
  obtain ⟨U, rfl⟩ : IsUnit u := unit_mat π hπ (by rw [hu]; simp)
  have hd : ∀ g, ∃ d, r g * (U : M4 R) = (U : M4 R) * Matrix.diagonal d := fun g => by
    have h1 : ((U⁻¹ : (M4 R)ˣ) * r g * U : M4 R) * Matrix.diagonal t =
        Matrix.diagonal t * ((U⁻¹ : (M4 R)ˣ) * r g * U : M4 R) := by
      have h2 : Matrix.diagonal t * (U⁻¹ : (M4 R)ˣ) = (U⁻¹ : (M4 R)ˣ) * Finsupp.linearCombination E (fun g => r g) x := by
        rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, hX, Units.inv_mul_cancel_left]
      rw [mul_assoc, ← hX, ← mul_assoc, ← mul_assoc, ← mul_assoc, h2, mul_assoc (U⁻¹ : (M4 R)ˣ).1, hXc, ← mul_assoc]
    have h3 : ((U⁻¹ : (M4 R)ˣ) * r g * U : M4 R).IsDiag := fun i j hij => by
      have h4 := congrFun (congrFun h1 i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h4
      have h5 : IsUnit (t i - t j) := unit_of π hπ (by
        rw [map_sub, ht, ht]
        exact hx ⟨(i, j), hij⟩)
      exact h5.mul_right_eq_zero.1 (by linear_combination -h4)
    exact ⟨_, by rw [h3.diagonal_diag, mul_assoc, Units.mul_inv_cancel_left]⟩
  have hS : (adj (U : M4 R) * U).IsDiag := fun i j hij => by
    obtain ⟨g, hg⟩ := hχ i j hij
    obtain ⟨d, hd⟩ := hd g
    have h1 : ∀ a, π (d a) = χ a g := fun a => by
      have := congrArg (fun M : M4 R => M.map (π : R →+* E)) hd
      simp only [Matrix.map_mul, hu, hr, Matrix.diagonal_map (map_zero _), mul_one, one_mul] at this
      exact (congrFun (Matrix.diagonal_injective this) a).symm
    have h2 : adj (Matrix.diagonal d) * (adj (U : M4 R) * U) * Matrix.diagonal d =
        algebraMap E R (θ g) • (adj (U : M4 R) * U) := by
      have h3 : adj (r g) * r g = _ := hG g
      rw [← mul_assoc, ← adj_mul, ← hd, mul_assoc, ← hd, adj_mul, mul_assoc, ← mul_assoc (adj (r g)), h3]
      simp
    have h4 := congrFun (congrFun h2 i) j
    rw [adj_diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h4
    have h5 : IsUnit (d i.rev * d j - algebraMap E R (θ g)) := unit_of π hπ (by
      rw [map_sub, map_mul, h1, h1, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← hθ g i, ← mul_sub]
      refine mul_ne_zero (fun h => ?_) (sub_ne_zero.2 hg.symm)
      have := map_mul (χ i.rev) g g⁻¹
      simp [h] at this)
    exact h5.mul_right_eq_zero.1 (by linear_combination h4)
  obtain ⟨s, hs⟩ : ∃ s, adj (U : M4 R) * (U : M4 R) = Matrix.diagonal s := ⟨_, hS.diagonal_diag.symm⟩
  have hs1 : ∀ i, π (s i) = 1 := fun i => by
    have := congrArg (fun M : M4 R => M.map (π : R →+* E)) hs
    simp only [Matrix.map_mul, ← adj_map, hu, adj_one, Matrix.diagonal_map (map_zero _), mul_one] at this
    simpa using (congrFun (congrFun this i) i).symm
  have hs2 : ∀ i, s i.rev = s i := fun i => by
    have := congrArg adj hs
    rw [adj_mul, adj_adj, hs, adj_diag] at this
    exact (congrFun (Matrix.diagonal_injective this) i).symm
  obtain ⟨a, ha⟩ := (unit_of π hπ (a := s 0) (by simp [hs1])).exists_right_inv
  obtain ⟨b, hb⟩ := (unit_of π hπ (a := s 1) (by simp [hs1])).exists_right_inv
  have ha1 : π a = 1 := by simpa [hs1] using congrArg π ha
  have hb1 : π b = 1 := by simpa [hs1] using congrArg π hb
  refine ⟨(U : M4 R) * Matrix.diagonal ![1, 1, b, a], ?_, ?_, fun g => ?_⟩
  · rw [Matrix.map_mul, hu, one_mul, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [ha1, hb1]
  · show _ = _
    rw [adj_mul, mul_assoc, ← mul_assoc (adj _) _ (Matrix.diagonal _), hs, adj_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, one_smul, ← Matrix.diagonal_one]
    congr 1
    ext i
    have e3 : s 3 = s 0 := hs2 0
    have e2 : s 2 = s 1 := hs2 1
    fin_cases i <;> simp [Fin.rev, e2, e3, ha, hb, mul_comm a, mul_comm b]
  · obtain ⟨d, hd⟩ := hd g
    refine ⟨d, ?_⟩
    rw [← mul_assoc, hd, mul_assoc, mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
include hπ in
private theorem liftSp [CharZero E] [Algebra E R'] (π' : R' →ₐ[E] E) (hπ' : ∀ a, π' a = 0 → IsNilpotent a)
    (p : R →ₐ[E] R') (hp : Function.Surjective p) (hc : π'.comp p = π) (u' : M4 R')
    (h1 : u'.map (π' : R' →+* E) = 1) (h2 : IsGSp 1 u') : ∃ u : M4 R, u.map (p : R →+* R') = u' ∧ IsGSp 1 u := by
  have h2' : adj u' * u' = 1 := by simpa [IsGSp] using h2
  have hm : (u' + 1).map (π' : R' →+* E) = (2 : E) • (1 : M4 E) := by
    rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, h1, two_smul]
  obtain ⟨W, hW⟩ := (unit_mat π' hπ' (M := u' + 1) (by rw [hm]; simp)).exists_left_inv
  have hW' : (u' + 1) * W = 1 := mul_eq_one_comm.1 hW
  have hY : adj ((u' - 1) * W) = -((u' - 1) * W) := by
    have e : (adj u' - 1) * (u' + 1) = -((adj u' + 1) * (u' - 1)) := by
      simp only [sub_mul, mul_add, add_mul, mul_sub, h2', mul_one, one_mul]
      abel
    have e2 : adj W * (adj u' + 1) = 1 := by rw [← adj_one, ← adj_add, ← adj_mul, hW', adj_one]
    have e3 : adj u' - 1 = (adj u' - 1) * (u' + 1) * W := by rw [mul_assoc, hW', mul_one]
    rw [adj_mul, adj_sub, adj_one, e3, e, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, e2, one_mul]
  have hY2 : 1 + (u' - 1) * W = u' * (1 - (u' - 1) * W) := by
    nth_rw 1 [← hW']
    nth_rw 3 [← hW']
    noncomm_ring
  have hY3 : ((u' - 1) * W).map (π' : R' →+* E) = 0 := by
    rw [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one, RingHom.mapMatrix_apply, h1, sub_self, zero_mul]
  generalize (u' - 1) * W = Y' at hY hY2 hY3
  obtain ⟨Y, hY4, hY5⟩ : ∃ Y : M4 R, Y.map (p : R →+* R') = Y' ∧ adj Y = -Y := by
    choose s hs using hp
    have e : (Y'.map s).map (p : R →+* R') = Y' := by
      ext i j
      exact hs _
    refine ⟨algebraMap E R 2⁻¹ • (Y'.map s - adj (Y'.map s)), ?_, by rw [adj_smul, adj_sub, adj_adj, ← smul_neg, neg_sub]⟩
    rw [Matrix.map_smul' _ _ _ (map_mul _), ← RingHom.mapMatrix_apply, map_sub, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, ← adj_map, e, hY, sub_neg_eq_add, ← two_smul E, RingHom.coe_coe, AlgHom.commutes,
      algebraMap_smul, smul_smul]
    simp
  have hY6 : Y.map (π : R →+* E) = 0 := by
    rw [← hY3, ← hY4, ← hc]
    rfl
  obtain ⟨Z, hZ⟩ := (unit_mat π hπ (M := 1 - Y) (by
    rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hY6]; simp)).exists_right_inv
  refine ⟨(1 + Y) * Z, ?_, ?_⟩
  · have e := congrArg (p : R →+* R').mapMatrix hZ
    rw [map_mul, map_sub, map_one, RingHom.mapMatrix_apply, hY4] at e
    rw [← RingHom.mapMatrix_apply, map_mul, map_add, map_one, RingHom.mapMatrix_apply _ Y, hY4, hY2, mul_assoc, e, mul_one]
  · show _ = _
    have e : (1 + -Y) * (1 + Y) = (1 + Y) * (1 - Y) := by noncomm_ring
    have e2 : adj Z * (1 + Y) = 1 := by
      have := congrArg adj hZ
      rwa [adj_mul, adj_sub, adj_one, hY5, sub_neg_eq_add] at this
    rw [adj_mul, adj_add, adj_one, hY5, one_smul, mul_assoc, ← mul_assoc (1 + -Y), e, mul_assoc, hZ, mul_one, e2]
end Mat
private theorem core {l : ℕ} [Fact l.Prime] {H E B B' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E]
    [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra E B] [IsScalarTower ℚ_[l] E B]
    [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [Algebra E B'] [IsScalarTower ℚ_[l] E B']
    (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (π' : B' →ₐ[E] E) (hπ' : ∀ a, π' a = 0 → IsNilpotent a)
    (p : B →ₐ[E] B') (hp : Function.Surjective p) (hpc : π'.comp p = π)
    (χ : Fin 4 → H →* E) (θ : H → E)
    (hθ : ∀ g i, χ i.rev g * χ i g = θ g) (hχ : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) (r' : H →* M4 B')
    (hc : ∀ g h, r' g * r' h = r' h * r' g) (hr : ∀ g, (r' g).map (π' : B' →+* E) = Matrix.diagonal fun i => χ i g)
    (hG : ∀ g, IsGSp (algebraMap E B' (θ g)) (r' g)) (hcont : ∀ a b, QCont l fun g => r' g a b) :
    ∃ r : H →* M4 B, (∀ a b, QCont l fun g => r g a b) ∧ (∀ g, IsGSp (algebraMap E B (θ g)) (r g)) ∧
      (∀ g, r' g = 1 → r g = 1) ∧ ∀ g, (r g).map (p : B →+* B') = r' g := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[l] E).injective
  letI : Algebra ℚ B := ((algebraMap ℚ_[l] B).comp (algebraMap ℚ ℚ_[l])).toAlgebra
  letI : Algebra ℚ B' := ((algebraMap ℚ_[l] B').comp (algebraMap ℚ ℚ_[l])).toAlgebra
  letI := moduleTopology ℚ_[l] B
  letI := moduleTopology ℚ_[l] B'
  haveI : IsModuleTopology ℚ_[l] B := ⟨rfl⟩
  haveI : IsModuleTopology ℚ_[l] B' := ⟨rfl⟩
  haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℚ_[l] B
  haveI : IsTopologicalRing B' := IsModuleTopology.isTopologicalRing ℚ_[l] B'
  haveI : IsNoetherianRing B := isNoetherian_of_tower ℚ_[l] inferInstance
  haveI : IsNoetherianRing B' := isNoetherian_of_tower ℚ_[l] inferInstance
  obtain ⟨n, hn⟩ : IsNilpotent (RingHom.ker π) :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).2 hπ
  obtain ⟨n', hn'⟩ : IsNilpotent (RingHom.ker π') :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).2 hπ'
  obtain ⟨s, hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  have hs1 : ∀ x, p (s x) = x := LinearMap.congr_fun hs
  have hs2 : Continuous s := IsModuleTopology.continuous_of_linearMap (s.restrictScalars ℚ_[l])
  have hpπ : ∀ x, π' (p x) = π x := fun x => by rw [← hpc]; rfl
  have hr'c : Continuous r' := continuous_matrix hcont
  have hχc : ∀ i, (Continuous fun g => algebraMap E B (χ i g)) ∧ Continuous fun g => algebraMap E B' (χ i g) := fun i => by
    have e : ∀ g, χ i g = π' (r' g i i) := fun g => by simpa using (congrFun (congrFun (hr g) i) i).symm
    simp only [e]
    exact ⟨(IsModuleTopology.continuous_of_linearMap
      ((Algebra.linearMap E B ∘ₗ π'.toLinearMap).restrictScalars ℚ_[l])).comp (hcont i i),
      (IsModuleTopology.continuous_of_linearMap
      ((Algebra.linearMap E B' ∘ₗ π'.toLinearMap).restrictScalars ℚ_[l])).comp (hcont i i)⟩
  obtain ⟨u', hu1, hu2, hu3⟩ := diagAll π' hπ' χ θ hθ hχ r' hc hr hG
  obtain ⟨u, hu4, hu5⟩ := liftSp π hπ π' hπ' p hp hpc u' hu1 hu2
  have a1 : adj u' * u' = 1 := by simpa [IsGSp] using hu2
  have a2 : u' * adj u' = 1 := mul_eq_one_comm.1 a1
  have b1 : adj u * u = 1 := by simpa [IsGSp] using hu5
  have b2 : u * adj u = 1 := mul_eq_one_comm.1 b1
  choose d hd using hu3
  have hd1 : ∀ g, Matrix.diagonal (d g) = adj u' * r' g * u' := fun g => by
    rw [mul_assoc, hd, ← mul_assoc, a1, one_mul]
  have hd2 : ∀ g i, d g i = (adj u' * r' g * u') i i := fun g i => by rw [← hd1, Matrix.diagonal_apply_eq]
  have hd3 : ∀ g, r' g = 1 → ∀ i, d g i = 1 := fun g hg i => by rw [hd2, hg, mul_one, a1, Matrix.one_apply_eq]
  have hd4 : ∀ g h i, d (g * h) i = d g i * d h i := fun g h i => by
    have : Matrix.diagonal (d (g * h)) = Matrix.diagonal (d g) * Matrix.diagonal (d h) := by
      rw [hd1, hd1, hd1, map_mul, mul_assoc _ u', ← mul_assoc u', ← mul_assoc u', a2, one_mul]
      simp only [mul_assoc]
    rw [Matrix.diagonal_mul_diagonal] at this
    exact congrFun (Matrix.diagonal_injective this) i
  have hd5 : ∀ g i, π' (d g i) = χ i g := fun g i => by
    have := congrArg (fun M : M4 B' => M.map (π' : B' →+* E)) (hd g)
    simp only [Matrix.map_mul, hu1, hr, Matrix.diagonal_map (map_zero _), mul_one, one_mul] at this
    exact (congrFun (Matrix.diagonal_injective this) i).symm
  have hd6 : ∀ g i, d g i.rev * d g i = algebraMap E B' (θ g) := fun g i => by
    have h3 : adj (r' g) * r' g = _ := hG g
    have : adj (Matrix.diagonal (d g)) * Matrix.diagonal (d g) = algebraMap E B' (θ g) • (1 : M4 B') := by
      rw [hd1, adj_mul, adj_mul, adj_adj, mul_assoc, mul_assoc, ← mul_assoc u', ← mul_assoc u', a2, one_mul,
        ← mul_assoc (adj (r' g)), h3, smul_mul_assoc, one_mul, mul_smul_comm, a1]
    rw [adj_diag, Matrix.diagonal_mul_diagonal] at this
    simpa using congrFun (congrFun this i) i
  have hχ1 : ∀ i g, χ i g * χ i g⁻¹ = 1 := fun i g => by rw [← map_mul, mul_inv_cancel, map_one]
  have hχ2 : ∀ g, r' g = 1 → ∀ i, χ i g = 1 := fun g hg i => by rw [← hd5, hd3 g hg, map_one]
  have hf : ∀ i, ∃ f : H →* B, Continuous f ∧ (∀ g, p (f g) = d g i * algebraMap E B' (χ i g⁻¹)) ∧
      ∀ g, r' g = 1 → f g = 1 := fun i => by
    obtain ⟨f, h1, h2, h3⟩ := liftChar hn hn' (p : B →+* B') s.toAddMonoidHom hs2 hs1
      (fun x hx => by
        show π (s x) = 0
        rw [← hpπ, hs1]
        exact hx)
      ⟨⟨fun g => d g i * algebraMap E B' (χ i g⁻¹), by simp [hd3 1 (map_one r')]⟩, fun a b => by
        simp only [hd4, mul_inv_rev, map_mul]
        ring⟩
      (by
        show Continuous fun g => d g i * algebraMap E B' (χ i g⁻¹)
        simp only [hd2]
        exact (((continuous_const.mul hr'c).mul continuous_const).matrix_elem i i).mul
          ((hχc i).2.comp continuous_inv))
      (fun g => by
        show π' (d g i * algebraMap E B' (χ i g⁻¹) - 1) = 0
        rw [map_sub, map_mul, hd5, AlgHom.commutes, map_one]
        exact sub_eq_zero.2 (hχ1 i g))
    refine ⟨f, h1, h2, fun g hg => h3 g ?_⟩
    show d g i * algebraMap E B' (χ i g⁻¹) = 1
    have := hχ1 i g
    rw [hχ2 g hg, one_mul] at this
    rw [hd3 g hg, this, map_one, one_mul]
  choose f hf1 hf2 hf3 using hf
  have hf4 : ∀ i g, f i g * f i g⁻¹ = 1 := fun i g => by rw [← map_mul, mul_inv_cancel, map_one]
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ : ∃ F : H → Fin 4 → B, Continuous F ∧ (∀ g h, F (g * h) = F g * F h) ∧
      (∀ g i, F g i.rev * F g i = 1) ∧ (∀ g, r' g = 1 → F g = 1) ∧
      ∀ g i, algebraMap E B' (χ i g) * p (F g i) = d g i := by
    refine ⟨fun g => ![f 0 g, f 1 g, f 1 g⁻¹, f 0 g⁻¹], ?_, fun g h => ?_, fun g i => ?_, fun g hg => ?_, fun g i => ?_⟩
    · fun_prop
    · ext i
      fin_cases i <;> simp [mul_comm]
    · fin_cases i
      exacts [(mul_comm _ _).trans (hf4 0 g), (mul_comm _ _).trans (hf4 1 g), hf4 1 g, hf4 0 g]
    · have : r' g⁻¹ = 1 := by
        have := map_mul r' g g⁻¹
        rw [mul_inv_cancel, map_one, hg, one_mul] at this
        exact this.symm
      ext i
      fin_cases i <;> simp [hf3 _ _ hg, hf3 _ _ this]
    · have e1 : ∀ i, algebraMap E B' (χ i g) * p (f i g) = d g i := fun i => by
        rw [hf2, mul_left_comm, ← map_mul, hχ1, map_one, mul_one]
      have e2 : ∀ i : Fin 4, algebraMap E B' (χ i.rev g) * p (f i g⁻¹) = d g i.rev := fun i => by
        rw [hf2, inv_inv, mul_left_comm, ← map_mul, hθ, ← hd6 g i, mul_left_comm, ← hd4, inv_mul_cancel,
          hd3 1 (map_one r'), mul_one]
      fin_cases i
      exacts [e1 0, e1 1, e2 1, e2 0]
  have h1 : ∀ g, r' g = 1 → u * (Matrix.diagonal fun i => algebraMap E B (χ i g) * F g i) * adj u = 1 := fun g hg => by
    simp [hχ2 g hg, hF4 g hg, b2]
  refine ⟨⟨⟨fun g => u * (Matrix.diagonal fun i => algebraMap E B (χ i g) * F g i) * adj u, h1 1 (map_one r')⟩,
    fun g h => ?_⟩, fun a b => ?_, fun g => ?_, h1, fun g => ?_⟩
  · rw [mul_assoc _ (adj u), ← mul_assoc (adj u), ← mul_assoc (adj u), b1, one_mul, ← mul_assoc, mul_assoc u,
      Matrix.diagonal_mul_diagonal]
    simp only [map_mul, hF2, Pi.mul_apply, mul_mul_mul_comm]
  · exact ((continuous_const.mul (continuous_pi fun i => (hχc i).1.mul
      ((continuous_apply i).comp hF1)).matrix_diagonal).mul continuous_const).matrix_elem a b
  · show adj (u * _ * adj u) * (u * _ * adj u) = _
    rw [adj_mul, adj_mul, adj_adj, adj_diag, mul_assoc, mul_assoc, ← mul_assoc (adj u), ← mul_assoc (adj u), b1, one_mul,
      ← mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have e : ∀ i : Fin 4, algebraMap E B (χ i.rev g) * F g i.rev * (algebraMap E B (χ i g) * F g i) =
        algebraMap E B (θ g) := fun i => by rw [mul_mul_mul_comm, ← map_mul, hθ, hF3, mul_one]
    simp only [e]
    rw [← Matrix.smul_one_eq_diagonal, smul_mul_assoc, one_mul, mul_smul_comm, b2]
  · show (u * _ * adj u).map _ = _
    rw [Matrix.map_mul, Matrix.map_mul, ← adj_map, hu4, Matrix.diagonal_map (map_zero _)]
    simp only [map_mul, RingHom.coe_coe, AlgHom.commutes, hF5]
    rw [← hd, mul_assoc, a2, mul_one]
end UpperTheory.V.Loc.RankFourLocalLifting
end

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
open UpperTheory.V.Loc.RankFourLocalLifting
namespace UpperTheory.V.Loc
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (hD : D.Good) (q : ℕ), q ∈ D.Sb → ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra ↥c.O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ↥c.O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing ↥c.O E] (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra ↥c.O B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ↥c.O B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower ↥c.O E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (B' : Type) [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [Algebra ↥c.O B'] [Algebra ℤ_[l] B'] [IsScalarTower ℤ_[l] ↥c.O B'] [IsScalarTower ℤ_[l] ℚ_[l] B'] [Algebra E B'] [IsScalarTower ↥c.O E B'] [IsScalarTower ℚ_[l] E B'] (π' : B' →ₐ[E] E) (hπ' : ∀ a, π' a = 0 → IsNilpotent a) (p : B →ₐ[E] B'), Function.Surjective p → π'.comp p = π → ∀ r' : D.Gp q →* M4 B', IsContinuousLiftOfRZero D (π' : B' →+* E) q r' → EqP D q r' → ∃ r : D.Gp q →* M4 B, IsContinuousLiftOfRZero D (π : B →+* E) q r ∧ EqP D q r ∧ mapRep (p : B →+* B') r = r' := by
  intro Ω _ _ _ l _ c D hD q hq E _ _ _ _ _ _ _ _ B _ _ _ _ _ _ _ _ _ _ π hπ B' _ _ _ _ _ _ _ _ _ _ π' hπ' p hp hpc r' hL hE
  obtain ⟨-, f2, -, -, f5, f6, -⟩ := UpperTheory.V.GradeZeroInterpolatingElement.facts D hD
  obtain ⟨⟨τ, hτ, hτ1, -⟩, hab⟩ := UpperTheory.V.GradeZeroInterpolatingElement.abP D hD q hq
  obtain ⟨hσ, -, hσ1⟩ := f2 q (Finset.mem_insert_of_mem hq)
  obtain ⟨t1, t2, t3⟩ := f5 q hq τ hτ
  have hinj : Function.Injective (algebraMap c.O E) := IsFractionRing.injective _ _
  let χ : Fin 4 → D.Gp q →* E := fun i =>
    (algebraMap c.O E).toMonoidHom.comp ((Units.coeHom c.O).comp ((D.ps i).comp (D.Gp q).subtype))
  have hχ : ∀ i (g : D.Gp q), χ i g = algebraMap c.O E (D.ps i g) := fun _ _ => rfl
  have hred : ∀ g : D.Gp q, mapRep (algebraMap c.O E) (D.r0At q) g = Matrix.diagonal fun i => χ i g := fun g =>
    Matrix.diagonal_map (d := fun i => (D.ps i g : c.O)) (map_zero (algebraMap c.O E))
  obtain ⟨r, h1, h2, h3, h4⟩ := core π hπ π' hπ' p hp hpc χ (fun g => algebraMap c.O E (D.th g))
    (fun g i => by rw [hχ, hχ, ← map_mul, ← Units.val_mul, mul_comm, ← MonoidHom.mul_apply, f6])
    (fun i j hij => by
      by_cases h : lamW i = lamW j
      · refine ⟨⟨τ, hτ.1⟩, fun e => ?_⟩
        have e1 : D.ps i τ = D.ps j τ := Units.ext (hinj e)
        revert i j
        simp [Fin.forall_fin_succ, Raw.ps, lamW, t1, t2, t3, hτ1, hτ1.symm]
      · exact ⟨⟨_, hσ⟩, fun e => hσ1 i j h (congrArg (residue c.O) (hinj e))⟩)
    r' (fun g h => by
      have := hE.2 (g * h * g⁻¹ * h⁻¹) (hab g g.2 h h.2)
      have e : g * h = g * h * g⁻¹ * h⁻¹ * (h * g) := by group
      rw [← map_mul, e, map_mul, this, one_mul, map_mul])
    (fun g => (DFunLike.congr_fun hL.red g).trans (hred g))
    (fun g => by
      rw [← IsScalarTower.algebraMap_apply]
      exact hE.1 g) hL.cont
  have h5 : mapRep (p : B →+* B') r = r' := MonoidHom.ext h4
  refine ⟨r, ⟨?_, h1⟩, ⟨fun g => ?_, fun g hg => h3 g (hE.2 g hg)⟩, h5⟩
  · rw [← hL.red, ← h5, ← hpc]
    rfl
  · rw [IsScalarTower.algebraMap_apply c.O E B]
    exact h2 g
end UpperTheory.V.Loc
