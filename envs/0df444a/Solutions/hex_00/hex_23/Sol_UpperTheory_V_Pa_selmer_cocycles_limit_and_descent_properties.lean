-- Prove2me | solution 1 for UpperTheory.V.Pa.selmer_cocycles_limit_and_descent_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:16.956035+00:00
-- url     : https://prove2.me/submissions/2b892470-742d-4393-8e10-497353df6820

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_b6.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SysCover
import Definitions.hex_7f.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_Loc_fin
import Definitions.hex_4c.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_InLim
import Definitions.hex_cf.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_EltLim
import Definitions.hex_40.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_CloseMap
import Definitions.hex_17.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_CommLim
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Definitions.hex_ee.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LimOut
import Definitions.hex_26.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LimKer
import Definitions.hex_09.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QuotProf
import Definitions.hex_34.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerCocyclesLimitAndDescentProperties
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_mk
import Theorems.hex_5c.hex_b1.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_apply
import Theorems.hex_02.hex_39.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_symm_apply
import Theorems.hex_95.hex_a8.Thm_GroundTheory_Global_Cyclotomic_val_unitsPadicEquiv_apply
import Theorems.hex_62.hex_f0.Thm_GroundTheory_Global_FiniteSubfield_coe_openSubgroup
import Theorems.hex_b1.hex_34.Thm_GroundTheory_Global_FiniteSubfield_quotientGaloisEquiv_mk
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
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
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
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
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
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_85.hex_2d.Thm_UpperTheory_V_AlgebraTools_exists_lim_hom_out
import Theorems.hex_e2.hex_1d.Thm_UpperTheory_V_AlgebraTools_limKer_sup
import Theorems.hex_62.hex_10.Thm_UpperTheory_V_AlgebraTools_topGen_iff
import Theorems.hex_e1.hex_22.Thm_UpperTheory_V_AlgebraTools_totallyDisconnected_quot
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_e4.hex_43.Thm_UpperTheory_V_Pa_close_map
import Theorems.hex_8b.hex_3a.Thm_UpperTheory_V_Pa_comm_lim
import Theorems.hex_2a.hex_ab.Thm_UpperTheory_V_Pa_elt_lim
import Theorems.hex_69.hex_6b.Thm_UpperTheory_V_Pa_in_lim
import Theorems.hex_f2.hex_2e.Thm_UpperTheory_V_Pa_loc_fin
import Theorems.hex_cc.hex_35.Thm_UpperTheory_V_Pa_pl_props
import Theorems.hex_a5.hex_b7.Thm_UpperTheory_V_Pa_sys_cover
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_symm_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.val_unitsPadicEquiv_apply
attribute [local simp] GroundTheory.Global.CyclotomicSymbol.ideleClassSymbol_mk
attribute [local simp] GroundTheory.Global.FiniteSubfield.coe_openSubgroup
attribute [local simp] GroundTheory.Global.FiniteSubfield.quotientGaloisEquiv_mk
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
attribute [local simp] GroundTheory.Global.coe_circleToUnits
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
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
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
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    S4 := by
  intro l _ L G0 T hT
  obtain ⟨Ph, i1, i2, i3, i4, i5, π, ct, hfg, hπ, hcomp⟩ := sys_cover l L G0 T hT
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  set K : Subgroup Ph := limKer (U : Filter ℕ) (fun N => (π N).ker) with hK
  have hKs := limKer_sup Ph ℕ U (fun N => (π N).ker)
  haveI : TotallyDisconnectedSpace (Ph ⧸ K) := (totallyDisconnected_quot Ph K hKs.1).1
  have sep : ∀ z : G0.Γ, (∀ W : OpenNormalSubgroup G0.Γ, z ∈ (W : Subgroup G0.Γ)) → z = 1 := by
    intro z hz
    have h1 := (totallyDisconnected_quot G0.Γ ⊥ (by simpa using isClosed_singleton)).2 z
      (fun O => by simpa using hz O)
    simpa using h1
  have swapW : ∀ (W : OpenNormalSubgroup G0.Γ) (a b : G0.Γ),
      b⁻¹ * a ∈ (W : Subgroup G0.Γ) → a * b⁻¹ ∈ (W : Subgroup G0.Γ) := by
    intro W a b h
    exact (Subgroup.Normal.mem_comm_iff inferInstance).1 h
  obtain ⟨F0, hF0c, hF0k, hF0u, hF0s⟩ := exists_lim_hom_out Ph G0.Γ ℕ hfg U (fun N => (π N).ker)
    (fun N => (T.h N).p.comp (π N)) (fun N => (T.h N).cont.comp (hπ N).1)
    (fun N x hx => by simp_all [MonoidHom.mem_ker])
  let hp : Ph ⧸ K →* G0.Γ := QuotientGroup.lift K F0 hF0k
  have hp_mk : ∀ g, hp (QuotientGroup.mk g) = F0 g := fun g => rfl
  have hp_cont : Continuous hp := by
    refine (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 ?_
    exact hF0c
  have hp_surj : Function.Surjective hp := by
    intro z
    obtain ⟨g, rfl⟩ := hF0s (fun N => ((T.h N).surj.comp (hπ N).2.1)) z
    exact ⟨_, hp_mk g⟩
  have unif : ∀ W : OpenNormalSubgroup G0.Γ, ∀ᶠ N in (U : Filter ℕ),
      ∀ g : Ph, (T.h N).p (π N g) * (hp (QuotientGroup.mk' K g))⁻¹ ∈ (W : Subgroup G0.Γ) := by
    intro W
    filter_upwards [hF0u W] with N hN g
    exact swapW W _ _ (hN g)
  have hct : hp (QuotientGroup.mk' K ct) = G0.c := by
    have h1 : ∀ W : OpenNormalSubgroup G0.Γ, (F0 ct)⁻¹ * G0.c ∈ (W : Subgroup G0.Γ) := by
      intro W
      obtain ⟨N, hN⟩ := (hF0u W).exists
      have h2 := hN ct
      simpa [(hπ N).2.2, (T.h N).c] using h2
    have h3 := sep _ h1
    exact (inv_mul_eq_one.1 h3)
  have modH : ∀ N (g : Ph), (T.h N).p (π N g) * (hp (QuotientGroup.mk' K g))⁻¹ ∈ (T.H : Subgroup G0.Γ) := by
    intro N g
    obtain ⟨M, hM⟩ := (unif T.H).exists
    have h1 := Subgroup.mul_mem _ (hcomp N M g) (hM g)
    simpa [mul_assoc] using h1
  have lift : ∀ (Y : Type) [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y]
      [TotallyDisconnectedSpace Y], PhiCond Y l → ∀ (f : ∀ N, Y →* (T.GN N).Γ) (f0 : Y →* G0.Γ),
      (∀ N, Continuous (f N)) → Continuous f0 → (∀ N y, (T.h N).p (f N y) = f0 y) →
      ∃ F : Y →* Ph ⧸ K, Continuous F ∧
        (∀ V : OpenNormalSubgroup Ph, ∀ᶠ N in (U : Filter ℕ), ∀ y,
          Close (π N) (QuotientGroup.mk' K) (V : Subgroup Ph) (f N y) (F y)) ∧
        ∀ y, hp (F y) = f0 y := by
    intro Y _ _ _ _ _ hphi f f0 hfc hf0c hf
    obtain ⟨P, hPn, hPfg, hPker⟩ := loc_fin l Y (Subgroup.comap f0 (T.H : Subgroup G0.Γ))
      (T.H.toOpenSubgroup.isOpen.preimage hf0c) hphi
    obtain ⟨F, hFc, hFconv⟩ := in_lim Ph Y (fun N => (T.GN N).Γ) π U P f
      (fun N => ⟨(hπ N).1, (hπ N).2.1⟩) hPfg
      (fun N => ⟨hfc N, hPker _ (f N) (Subgroup.comap (T.h N).p (T.H : Subgroup G0.Γ)) (hfc N) (hT.2 N)
        (fun y hy => by simpa [Subgroup.mem_comap, hf] using hy)⟩)
    refine ⟨F, hFc, hFconv, fun y => ?_⟩
    refine close_map Ph (Ph ⧸ K) G0.Γ (fun N => (T.GN N).Γ) π (QuotientGroup.mk' K) (fun N => (T.h N).p) hp U
      (fun N => f N y) (F y) (f0 y) (hp_cont.comp continuous_quot_mk) unif
      (fun V => (hFconv V).mono fun N h => h y) (fun W => Filter.Eventually.of_forall fun N => ?_)
    simp [hf]
  have hv := fun v => lift (L.Gv v) (T.phiV v) (fun N => (T.GN N).η.ker.subtype.comp ((T.GN N).φ v))
    (G0.η.ker.subtype.comp (G0.φ v)) (fun N => continuous_subtype_val.comp ((T.GN N).φ_cont v))
    (continuous_subtype_val.comp (G0.φ_cont v)) (fun N y => (T.h N).φ v y)
  choose Fv hFvc hFvconv hFvp using hv
  have hu := fun u => lift (L.Gu u) (T.phiU u) (fun N => (T.GN N).η.ker.subtype.comp ((T.GN N).φu u))
    (G0.η.ker.subtype.comp (G0.φu u)) (fun N => continuous_subtype_val.comp ((T.GN N).φu_cont u))
    (continuous_subtype_val.comp (G0.φu_cont u)) (fun N y => (T.h N).φu u y)
  choose Fu hFuc hFuconv hFup using hu
  have memv : ∀ v y, Fv v y ∈ (G0.η.comp hp).ker := by
    intro v y
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hFvp v y]
    exact (G0.φ v y).2
  have memu : ∀ u y, Fu u y ∈ (G0.η.comp hp).ker := by
    intro u y
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hFup u y]
    exact (G0.φu u y).2
  let G : Glob l L :=
    { Γ := Ph ⧸ K
      η := G0.η.comp hp
      η_open := by
        rw [← MonoidHom.comap_ker]
        exact G0.η_open.preimage hp_cont
      c := QuotientGroup.mk' K ct
      c_sq := by
        rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        intro O
        refine Filter.Eventually.of_forall fun N => Subgroup.mem_sup_left ?_
        simp [MonoidHom.mem_ker, (hπ N).2.2, (T.GN N).c_sq]
      η_c := by
        rw [MonoidHom.comp_apply, hct, G0.η_c]
      ε := G0.ε.comp hp
      ε_cont := G0.ε_cont.comp hp_cont
      φ := fun v => (Fv v).codRestrict _ (memv v)
      φ_cont := fun v => (hFvc v).subtype_mk _
      φu := fun u => (Fu u).codRestrict _ (memu u)
      φu_cont := fun u => (hFuc u).subtype_mk _ }
  let h : G.Hom G0 :=
    { p := hp
      cont := hp_cont
      surj := hp_surj
      η := fun g => rfl
      c := hct
      ε := fun g => rfl
      φ := fun v g => hFvp v g
      φu := fun u g => hFup u g }
  have hPL : ∀ (W : OpenNormalSubgroup G0.Γ), PL l (T.H : Subgroup G0.Γ) ≤ (W : Subgroup G0.Γ) := by
    intro W
    rw [hT.1]
    exact bot_le
  have eph : ∀ j : Fin T.q, ∃ b : Ph ⧸ K, (∀ V : OpenNormalSubgroup Ph, ∀ᶠ N in (U : Filter ℕ),
      Close (π N) (QuotientGroup.mk' K) (V : Subgroup Ph) ((T.ph N j : (T.GN N).Γ)) b) ∧
      hp b = (T.sg j : G0.Γ) := by
    intro j
    obtain ⟨b, hb⟩ := elt_lim Ph (Ph ⧸ K) (fun N => (T.GN N).Γ) π (QuotientGroup.mk' K) U
      (fun N => (T.ph N j : (T.GN N).Γ)) (fun N => (hπ N).2.1)
    refine ⟨b, hb, ?_⟩
    exact close_map Ph (Ph ⧸ K) G0.Γ (fun N => (T.GN N).Γ) π (QuotientGroup.mk' K) (fun N => (T.h N).p) hp U
      (fun N => (T.ph N j : (T.GN N).Γ)) b _ (hp_cont.comp continuous_quot_mk) unif hb
      (fun W => hU (T.ph_lim W j (hPL W)))
  have eta : ∀ j : Fin T.q, ∃ b : Ph ⧸ K, (∀ V : OpenNormalSubgroup Ph, ∀ᶠ N in (U : Filter ℕ),
      Close (π N) (QuotientGroup.mk' K) (V : Subgroup Ph) ((T.ta N j : (T.GN N).Γ)) b) ∧
      hp b = 1 := by
    intro j
    obtain ⟨b, hb⟩ := elt_lim Ph (Ph ⧸ K) (fun N => (T.GN N).Γ) π (QuotientGroup.mk' K) U
      (fun N => (T.ta N j : (T.GN N).Γ)) (fun N => (hπ N).2.1)
    refine ⟨b, hb, ?_⟩
    refine close_map Ph (Ph ⧸ K) G0.Γ (fun N => (T.GN N).Γ) π (QuotientGroup.mk' K) (fun N => (T.h N).p) hp U
      (fun N => (T.ta N j : (T.GN N).Γ)) b _ (hp_cont.comp continuous_quot_mk) unif hb
      (fun W => Filter.Eventually.of_forall fun N => ?_)
    simp [T.ta_ker N j]
  choose bph hbph hbphp using eph
  choose bta hbta hbtap using eta
  have memph : ∀ j, bph j ∈ G.η.ker := by
    intro j
    show G0.η (hp (bph j)) = 1
    rw [hbphp j]
    exact (T.sg j).2
  have memta : ∀ j, bta j ∈ G.η.ker := by
    intro j
    show G0.η (hp (bta j)) = 1
    rw [hbtap j, map_one]
  have hcomm : ∀ j, bph j * bta j = bta j * bph j := by
    intro j
    refine comm_lim l Ph (Ph ⧸ K) (fun N => (T.GN N).Γ) π (QuotientGroup.mk' K) U
      (fun N => (T.ph N j : (T.GN N).Γ)) (fun N => (T.ta N j : (T.GN N).Γ)) (fun N => T.Nq N j)
      (bph j) (bta j) hU (fun N => ⟨(hπ N).1, (hπ N).2.1⟩) continuous_quot_mk
      (fun V => by simpa [QuotientGroup.ker_mk'] using hKs.2.1 V) (hbph j) (hbta j)
      (fun N => T.Nq_mod N j) (fun N => ?_) (fun N W => ?_)
    · have e := T.tame N j
      rw [hT.2 N, Subgroup.mem_bot, OneMemClass.coe_eq_one, inv_mul_eq_one] at e
      have e2 := congrArg Subtype.val e
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubmonoidClass.coe_pow] at e2
      exact e2.symm
    · have hpl := (pl_props l (T.GN N).Γ (Subgroup.comap (T.h N).p (T.H : Subgroup G0.Γ))
        (T.H.toOpenSubgroup.isOpen.preimage (T.h N).cont)).2.2.2.1 W
      refine hpl.1 (by rw [hT.2 N]; exact bot_le) _ ?_
      simp [Subgroup.mem_comap, T.ta_ker N j]
  obtain ⟨s, hs, hsg⟩ := hfg
  exact ⟨
    { Ph := Ph
      fg := ⟨hs.toFinset, by simpa [topGen_iff] using hsg⟩
      U := U
      U_le := hU
      π := π
      π_cont := fun N => (hπ N).1
      π_surj := fun N => (hπ N).2.1
      G := G
      h := h
      πo := QuotientGroup.mk' K
      πo_cont := continuous_quot_mk
      πo_surj := QuotientGroup.mk'_surjective K
      modH := modH
      ct := ct
      ct_N := fun N => (hπ N).2.2
      ct_o := rfl
      ker_lim := fun V => by
        rw [QuotientGroup.ker_mk']
        exact hKs.2.1 V
      p_lim := unif
      φ_lim := fun V => Filter.eventually_all.2 fun v => hFvconv v V
      φu_lim := fun V => Filter.eventually_all.2 fun u => hFuconv u V
      ph := fun j => ⟨bph j, memph j⟩
      ta := fun j => ⟨bta j, memta j⟩
      ph_lim := fun V => Filter.eventually_all.2 fun j => hbph j V
      ta_lim := fun V => Filter.eventually_all.2 fun j => hbta j V
      comm := fun j => Subtype.ext (hcomm j)
      p_ph := fun j => Subtype.ext (hbphp j)
      p_ta := fun j => Subtype.ext (hbtap j) }⟩
end UpperTheory.V.Pa
