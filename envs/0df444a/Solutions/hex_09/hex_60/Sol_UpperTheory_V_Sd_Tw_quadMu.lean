-- Prove2me | solution 1 for UpperTheory.V.Sd.Tw.quadMu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:59.022529+00:00
-- url     : https://prove2.me/submissions/8faaa86c-ee28-44d9-81df-010d5f25bbbd

import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_21.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_ExistsQuadraticGaussSum
import Definitions.hex_6b.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_QuadMu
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
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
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
import Theorems.hex_10.hex_0f.Thm_UpperTheory_V_Base_mem_galOf
import Theorems.hex_02.hex_cd.Thm_UpperTheory_V_CF_gauss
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Base
namespace UpperTheory.V.Sd.Tw
section
variable {Ω : Type} [Field Ω] {s : Ω →+* Ω}
private theorem fx_of {a : ℤ} {x : Ω} (hx : x ^ 2 = (a : Ω)) (hs : s x = x) : Fx s a := by
  intro δ hδ
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hδ.trans hx.symm) with h | h
  · rw [h, hs]
  · rw [h, map_neg, hs]
private theorem fx_mul [IsAlgClosed Ω] {a b : ℤ} (ha : Fx s a) (hb : Fx s b) : Fx s (a * b) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a : Ω) two_pos
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (b : Ω) two_pos
  refine fx_of (x := α * β) ?_ ?_
  · rw [mul_pow, hα, hβ]
    push_cast
    ring
  · rw [map_mul, ha α hα, hb β hβ]
private theorem fx_one : Fx s 1 := fx_of (x := 1) (by simp) (map_one s)
private theorem fx_pow [IsAlgClosed Ω] {a : ℤ} (ha : Fx s a) (k : ℕ) : Fx s (a ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact fx_one
  | succ k ih =>
    rw [pow_succ]
    exact fx_mul ih ha
private theorem fx_four : Fx s 4 := by
  refine fx_of (x := 2) ?_ (map_ofNat s 2)
  push_cast
  norm_num
variable {M : ℕ}
private theorem fix_dvd (h : ∀ ζ : Ω, ζ ^ M = 1 → s ζ = ζ) {n : ℕ} (hn : n ∣ M) {ζ : Ω} (hζ : ζ ^ n = 1) :
    s ζ = ζ := by
  obtain ⟨k, rfl⟩ := hn
  exact h ζ (by rw [pow_mul, hζ, one_pow])
private theorem fx_neg_one (h : ∀ ζ : Ω, ζ ^ M = 1 → s ζ = ζ) (h4 : 4 ∣ M) : Fx s (-1) := by
  intro δ hδ
  apply fix_dvd h h4
  rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, hδ]
  push_cast
  norm_num
private theorem fx_two [IsAlgClosed Ω] (h : ∀ ζ : Ω, ζ ^ M = 1 → s ζ = ζ) (h8 : 8 ∣ M) : Fx s 2 := by
  intro δ hδ
  have hδ' : δ ^ 2 = 2 := by
    rw [hδ]
    push_cast
    rfl
  by_cases h2 : (2 : Ω) = 0
  · have : δ = 0 := by
      rw [h2] at hδ'
      exact pow_eq_zero_iff (two_ne_zero) |>.1 hδ'
    rw [this, map_zero]
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
  obtain ⟨t, ht⟩ : ∃ t : Ω, 2 * t = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  obtain ⟨η, hη⟩ : ∃ η : Ω, η = (1 + i) * δ * t := ⟨_, rfl⟩
  have hη2 : η ^ 2 = i := by
    rw [hη]
    linear_combination (1 + i) ^ 2 * t ^ 2 * hδ' + 2 * t ^ 2 * hi + i * (2 * t + 1) * ht
  have hsi : s i = i := by
    apply fix_dvd h h8
    rw [show i ^ 8 = (i ^ 2) ^ 4 by ring, hi]
    norm_num
  have hsη : s η = η := by
    apply fix_dvd h h8
    rw [show η ^ 8 = ((η ^ 2) ^ 2) ^ 2 by ring, hη2, hi]
    norm_num
  have hδη : δ = η * (1 - i) := by
    rw [hη]
    linear_combination (-δ) * ht + δ * t * hi
  rw [hδη, map_mul, map_sub, map_one, hsη, hsi]
private theorem fx_odd [IsAlgClosed Ω] [CharZero Ω] (h : ∀ ζ : Ω, ζ ^ M = 1 → s ζ = ζ) (n : ℕ) :
    n % 2 = 1 → n ∣ M → ∃ a : ℤ, a % 4 = 1 ∧ a.natAbs = n ∧ Fx s a := by
  induction n using Nat.recOnMul with
  | zero =>
    intro h0
    simp at h0
  | one =>
    intro _ _
    exact ⟨1, rfl, rfl, fx_one⟩
  | prime p hp =>
    intro hodd hpM
    haveI := Fact.mk hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      simp at hodd
    haveI : NeZero ((p : ℕ) : Ω) := ⟨by exact_mod_cast hp.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
    obtain ⟨⟨x, hx⟩, hσ⟩ := UpperTheory.V.CF.gauss Ω p ζ hp2 hζ
    have hsζ : s ζ = ζ := fix_dvd h hpM hζ.pow_eq_one
    have hsx : s x = x := by
      have := (hσ x hx).2 s 1 (by rw [pow_one]; exact hsζ)
      simpa using this
    refine ⟨UpperTheory.V.CF.pStar p, ?_, ?_, fx_of hx hsx⟩
    · unfold UpperTheory.V.CF.pStar
      rcases Nat.even_or_odd (p / 2) with he | ho
      · rw [he.neg_one_pow, one_mul]
        obtain ⟨j, hj⟩ := he
        omega
      · rw [ho.neg_one_pow, neg_one_mul]
        obtain ⟨j, hj⟩ := ho
        omega
    · simp [UpperTheory.V.CF.pStar, Int.natAbs_mul, Int.natAbs_pow]
  | mul a b iha ihb =>
    intro hodd hab
    have ho := Nat.odd_mul.1 (Nat.odd_iff.2 hodd)
    obtain ⟨x, hx1, hx2, hx3⟩ := iha (Nat.odd_iff.1 ho.1) (dvd_trans (dvd_mul_right a b) hab)
    obtain ⟨y, hy1, hy2, hy3⟩ := ihb (Nat.odd_iff.1 ho.2) (dvd_trans (dvd_mul_left b a) hab)
    refine ⟨x * y, ?_, ?_, fx_mul hx3 hy3⟩
    · rw [Int.mul_emod, hx1, hy1]
      norm_num
    · rw [Int.natAbs_mul, hx2, hy2]
private theorem fx_disc [IsAlgClosed Ω] [CharZero Ω] {d : ℤ} (hd0 : d ≠ 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (h : ∀ ζ : Ω, ζ ^ d.natAbs = 1 → s ζ = ζ) : Fx s d := by
  obtain ⟨k, m, hm, hdk⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hd0)
  obtain ⟨a, ha4, ham, hfa⟩ :=
    fx_odd h m (Nat.odd_iff.1 hm) (by rw [hdk]; exact dvd_mul_left m _)
  have hda : d = 2 ^ k * a ∨ d = -(2 ^ k * a) := by
    apply Int.natAbs_eq_natAbs_iff.1
    rw [Int.natAbs_mul, ham, hdk]
    simp
  have h4 : 2 ≤ k → 4 ∣ d.natAbs := fun hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [hdk, pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
  have hpk : 2 ≤ k → Fx s (2 ^ k) := fun hk => by
    rcases Nat.eq_or_lt_of_le hk with hk2 | hk3
    · rw [← hk2]
      have e : (2 : ℤ) ^ 2 = 4 := by norm_num
      rw [e]
      exact fx_four
    · apply fx_pow (fx_two h ?_)
      have h3 : 3 ≤ k := hk3
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [hdk, pow_add]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp at hda
      rcases hda with rfl | rfl
      · exact hfa
      · omega
    · exfalso
      simp at hda
      omega
  · rcases hda with rfl | rfl
    · exact fx_mul (hpk hk) hfa
    · rw [neg_eq_neg_one_mul]
      exact fx_mul (fx_neg_one h (h4 hk)) (fx_mul (hpk hk) hfa)
end
private theorem exists_sq_sub_trace_mul_eq_rat_of_finrank_two {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (x : K) : ∃ r : ℚ, x ^ 2 - algebraMap ℚ K (Algebra.trace ℚ K x) * x = algebraMap ℚ K r := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ K hK
  set M := Algebra.leftMulMatrix b x with hM
  have hnd : M.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h2 : M.charpoly.coeff 2 = 1 := by
    have := (Matrix.charpoly_monic M).leadingCoeff
    rwa [Polynomial.leadingCoeff, hnd] at this
  have htr : Algebra.trace ℚ K x = -M.charpoly.coeff 1 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_eq_neg_charpoly_coeff]
    rfl
  have hzero : Polynomial.aeval x M.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range, hnd] at hzero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, h2,
    one_smul, Algebra.smul_def, mul_one, map_one, one_mul] at hzero
  refine ⟨-M.charpoly.coeff 0, ?_⟩
  rw [htr, map_neg, map_neg]
  linear_combination hzero
private theorem two_mul_mul_sub_trace_eq_rat_of_finrank_two {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (x y : K) : 2 * x * y - algebraMap ℚ K (Algebra.trace ℚ K x) * y
      - algebraMap ℚ K (Algebra.trace ℚ K y) * x
      = algebraMap ℚ K (Algebra.trace ℚ K (x * y) - Algebra.trace ℚ K x * Algebra.trace ℚ K y) := by
  obtain ⟨r1, h1⟩ := exists_sq_sub_trace_mul_eq_rat_of_finrank_two hK (x + y)
  obtain ⟨r2, h2⟩ := exists_sq_sub_trace_mul_eq_rat_of_finrank_two hK x
  obtain ⟨r3, h3⟩ := exists_sq_sub_trace_mul_eq_rat_of_finrank_two hK y
  simp only [map_add] at h1
  have hE : 2 * x * y - algebraMap ℚ K (Algebra.trace ℚ K x) * y
      - algebraMap ℚ K (Algebra.trace ℚ K y) * x = algebraMap ℚ K (r1 - r2 - r3) := by
    rw [map_sub, map_sub, ← h1, ← h2, ← h3]
    ring
  have e2 : 2 * x * y - algebraMap ℚ K (Algebra.trace ℚ K x) * y
      - algebraMap ℚ K (Algebra.trace ℚ K y) * x
      = (2 : ℚ) • (x * y) - Algebra.trace ℚ K x • y - Algebra.trace ℚ K y • x := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have hT := congrArg (Algebra.trace ℚ K) hE
  rw [e2, Algebra.trace_algebraMap, hK, map_sub, map_sub, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul] at hT
  rw [hE]
  congr 1
  push_cast at hT
  linarith
private theorem sub_smul_mul_sub_smul_eq_zero_of_quadratic {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) :
    (discr K % 4 = 0 ∨ discr K % 4 = 1) ∧ ∃ δ : K, δ ^ 2 = (discr K : K) ∧
      ∀ x : K, ∃ a b : ℚ, 2 * x * δ = (a : K) * δ + (b : K) := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hK]
  set bb := (integralBasis K).reindex (Fintype.equivFinOfCardEq hcard) with hbb
  have hint : ∀ i, IsIntegral ℤ (bb i) := fun i => by
    rw [hbb, Module.Basis.reindex_apply, integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  have hD : ((discr K : ℤ) : ℚ) = Algebra.discr ℚ bb := by
    rw [coe_discr, hbb, Module.Basis.coe_reindex, Algebra.discr_reindex]
  rw [Algebra.discr_def, Matrix.det_fin_two] at hD
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply] at hD
  have hone : (bb.repr 1 0) • bb 0 + (bb.repr 1 1) • bb 1 = 1 := by
    have := bb.sum_repr 1
    rwa [Fin.sum_univ_two] at this
  have hi0 := hint 0
  have hi1 := hint 1
  generalize bb.repr 1 0 = c0 at hone
  generalize bb.repr 1 1 = c1 at hone
  generalize bb 0 = x0 at hone hD hi0
  generalize bb 1 = x1 at hone hD hi1
  rw [mul_comm x1 x0] at hD
  have tr1 : Algebra.trace ℚ K 1 = 2 := by
    rw [← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, hK]
    norm_num
  have R0 : Algebra.trace ℚ K x0
      = c0 * Algebra.trace ℚ K (x0 * x0) + c1 * Algebra.trace ℚ K (x0 * x1) := by
    have h : x0 = c0 • (x0 * x0) + c1 • (x0 * x1) := by
      calc x0 = x0 * 1 := (mul_one _).symm
        _ = x0 * (c0 • x0 + c1 • x1) := by rw [hone]
        _ = _ := by rw [mul_add, mul_smul_comm, mul_smul_comm]
    conv_lhs => rw [h]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have R1 : Algebra.trace ℚ K x1
      = c0 * Algebra.trace ℚ K (x0 * x1) + c1 * Algebra.trace ℚ K (x1 * x1) := by
    have h : x1 = c0 • (x0 * x1) + c1 • (x1 * x1) := by
      calc x1 = 1 * x1 := (one_mul _).symm
        _ = (c0 • x0 + c1 • x1) * x1 := by rw [hone]
        _ = _ := by rw [add_mul, smul_mul_assoc, smul_mul_assoc]
    conv_lhs => rw [h]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have R2 : 2 = c0 * Algebra.trace ℚ K x0 + c1 * Algebra.trace ℚ K x1 := by
    have := congrArg (Algebra.trace ℚ K) hone
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, tr1] at this
    exact this.symm
  have errorNonneg := two_mul_mul_sub_trace_eq_rat_of_finrank_two hK x0 x0
  have E11 := two_mul_mul_sub_trace_eq_rat_of_finrank_two hK x1 x1
  have bivariateExponentMonomial := two_mul_mul_sub_trace_eq_rat_of_finrank_two hK x0 x1
  simp only [map_sub, map_mul] at errorNonneg E11 bivariateExponentMonomial
  have hZ : ∀ y : K, IsIntegral ℤ y → ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K y := fun y hy => by
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) hy)
    exact ⟨n, by rw [← hn]; simp⟩
  obtain ⟨n0, hn0⟩ := hZ x0 hi0
  obtain ⟨n1, hn1⟩ := hZ x1 hi1
  obtain ⟨m01, hm01⟩ := hZ (x0 * x1) (hi0.mul hi1)
  obtain ⟨δ, hδd⟩ : ∃ δ : K, δ = algebraMap ℚ K (Algebra.trace ℚ K x1) * x0
      - algebraMap ℚ K (Algebra.trace ℚ K x0) * x1 := ⟨_, rfl⟩
  have htd : Algebra.trace ℚ K δ = 0 := by
    rw [hδd, map_sub, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have hsecond : ∀ x : K, ∃ a b : ℚ, 2 * x * δ = (a : K) * δ + (b : K) := by
    intro x
    have E := two_mul_mul_sub_trace_eq_rat_of_finrank_two hK x δ
    rw [htd, map_zero, zero_mul, sub_zero, mul_zero, sub_zero] at E
    refine ⟨Algebra.trace ℚ K x, Algebra.trace ℚ K (x * δ), ?_⟩
    have hc : ∀ r : ℚ, (r : K) = algebraMap ℚ K r := fun r => by simp
    rw [hc, hc]
    linear_combination E
  generalize Algebra.trace ℚ K (x0 * x0) = T00 at R0 errorNonneg hD
  generalize Algebra.trace ℚ K (x1 * x1) = T11 at R1 E11 hD
  generalize Algebra.trace ℚ K (x0 * x1) = T01 at R0 R1 bivariateExponentMonomial hD hm01
  generalize Algebra.trace ℚ K x0 = t0 at R0 R2 errorNonneg bivariateExponentMonomial hn0 hδd
  generalize Algebra.trace ℚ K x1 = t1 at R1 R2 E11 bivariateExponentMonomial hn1 hδd
  have hQ : t1 ^ 2 * T00 - 2 * t0 * t1 * T01 + t0 ^ 2 * T11 = 2 * ((discr K : ℤ) : ℚ) := by
    rw [hD, R0, R1]
    rw [R0, R1] at R2
    linear_combination (-(T00 * T11 - T01 * T01)) * R2
  have hsq : δ ^ 2 = ((discr K : ℤ) : K) := by
    have hQ' := congrArg (algebraMap ℚ K) hQ
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast] at hQ'
    rw [hδd]
    linear_combination (algebraMap ℚ K t1 ^ 2 / 2) * errorNonneg
      - (algebraMap ℚ K t0 * algebraMap ℚ K t1) * bivariateExponentMonomial + (algebraMap ℚ K t0 ^ 2 / 2) * E11
      + (1 / 2 : K) * hQ'
  obtain ⟨ν, hνd⟩ : ∃ ν : K, ν = x0 * (algebraMap ℚ K t1 - x1) * ((algebraMap ℚ K t0 - x0) * x1) :=
    ⟨_, rfl⟩
  have hν : δ ^ 2 = (algebraMap ℚ K t0 * algebraMap ℚ K t1 - algebraMap ℚ K T01) ^ 2 - 4 * ν := by
    rw [hδd, hνd]
    linear_combination (-((algebraMap ℚ K t1 * x0 + algebraMap ℚ K t0 * x1 - 2 * x0 * x1)
      + algebraMap ℚ K t0 * algebraMap ℚ K t1 - algebraMap ℚ K T01)) * bivariateExponentMonomial
  have hIc : ∀ n : ℤ, IsIntegral ℤ (algebraMap ℚ K (n : ℚ)) := fun n => by
    have := isIntegral_algebraMap (R := ℤ) (A := K) (x := n)
    simpa using this
  have hνint : IsIntegral ℤ ν := by
    have ha0 := hIc n0
    have ha1 := hIc n1
    rw [hn0] at ha0
    rw [hn1] at ha1
    rw [hνd]
    exact (hi0.mul (ha1.sub hi1)).mul ((ha0.sub hi0).mul hi1)
  have hνq : ν = algebraMap ℚ K (((t0 * t1 - T01) ^ 2 - ((discr K : ℤ) : ℚ)) / 4) := by
    simp only [map_div₀, map_sub, map_pow, map_mul, map_intCast, map_ofNat]
    linear_combination (1 / 4 : K) * hν - (1 / 4 : K) * hsq
  obtain ⟨q, hq⟩ : ∃ n : ℤ, (n : ℚ) = ((t0 * t1 - T01) ^ 2 - ((discr K : ℤ) : ℚ)) / 4 := by
    have h1 : IsIntegral ℤ (((t0 * t1 - T01) ^ 2 - ((discr K : ℤ) : ℚ)) / 4) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).1 (hνq ▸ hνint)
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
    exact ⟨n, by rw [← hn]; simp⟩
  rw [← hn0, ← hn1, ← hm01] at hq
  have hDZ : discr K = (n0 * n1 - m01) ^ 2 - 4 * q := by
    have : ((discr K : ℤ) : ℚ) = (((n0 * n1 - m01) ^ 2 - 4 * q : ℤ) : ℚ) := by
      push_cast
      linear_combination 4 * hq
    exact_mod_cast this
  refine ⟨?_, δ, hsq, hsecond⟩
  rw [hDZ]
  generalize n0 * n1 - m01 = σ
  rcases Int.even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have e : (k + k) ^ 2 - 4 * q = 4 * (k * k - q) := by ring
    rw [e]
    simp
  · right
    have e : (2 * k + 1) ^ 2 - 4 * q = 4 * (k * k + k - q) + 1 := by ring
    rw [e]
    generalize k * k + k - q = X
    omega
end UpperTheory.V.Sd.Tw
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Tw
namespace UpperTheory.V.Sd.Tw
theorem _root_.solution (K Ω : Type) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra K Ω]
    (hK : Module.finrank ℚ K = 2) (s : G ℚ Ω) (hs : ∀ ζ : Ω, ζ ^ (discr K).natAbs = 1 → s ζ = ζ) : s ∈ galOf ℚ K Ω := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨hd4, δ, hδ, hx⟩ := sub_smul_mul_sub_smul_eq_zero_of_quadratic hK
  have hD : discr K ≠ 0 := NumberField.discr_ne_zero K
  obtain ⟨δ', hδ'⟩ : ∃ δ' : Ω, δ' = algebraMap K Ω δ := ⟨_, rfl⟩
  have hδ'2 : δ' ^ 2 = ((discr K : ℤ) : Ω) := by
    rw [hδ', ← map_pow, hδ, map_intCast]
  have hsδ : s δ' = δ' := fx_disc (s := (s : Ω →+* Ω)) hD hd4 (fun ζ hζ => hs ζ hζ) δ' hδ'2
  have hδ0 : δ' ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, eq_comm, Int.cast_eq_zero] at hδ'2
    exact hD hδ'2
  rw [mem_galOf]
  intro x
  obtain ⟨a, b, hab⟩ := hx x
  have hab' : 2 * algebraMap K Ω x * δ' = (a : Ω) * δ' + (b : Ω) := by
    have := congrArg (algebraMap K Ω) hab
    simpa [map_mul, map_add, map_ratCast, map_ofNat, hδ'] using this
  have hs2 := congrArg s hab'
  rw [map_mul, map_mul, map_add, map_mul, map_ratCast, map_ratCast, hsδ, map_ofNat] at hs2
  have h0 : (2 * δ') * (s (algebraMap K Ω x) - algebraMap K Ω x) = 0 := by
    linear_combination hs2 - hab'
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact absurd h0 (mul_ne_zero two_ne_zero hδ0)
  · exact sub_eq_zero.1 h0
end UpperTheory.V.Sd.Tw
