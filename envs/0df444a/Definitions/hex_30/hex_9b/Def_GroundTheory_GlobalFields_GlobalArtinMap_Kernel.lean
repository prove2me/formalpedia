-- Prove2me | Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
-- name    : GroundTheory_GlobalFields_GlobalArtinMap_Kernel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:24.077951+00:00
-- url     : https://prove2.me/theorems/309bc0aa-511f-5a93-95ea-13f222e6ac45
-- title:
--   Kernel
-- statement:
--   Definitions and structural lemmas for Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/Kernel.lean

import Mathlib
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_mk
import Theorems.hex_5c.hex_b1.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_apply
import Theorems.hex_02.hex_39.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_symm_apply
import Theorems.hex_95.hex_a8.Thm_GroundTheory_Global_Cyclotomic_val_unitsPadicEquiv_apply
import Theorems.hex_62.hex_f0.Thm_GroundTheory_Global_FiniteSubfield_coe_openSubgroup
import Theorems.hex_b1.hex_34.Thm_GroundTheory_Global_FiniteSubfield_quotientGaloisEquiv_mk
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_1b.hex_8d.Thm_GroundTheory_Global_IdeleClassGroup_continuous_mk
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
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
import Theorems.hex_dc.hex_90.Thm_GroundTheory_Global_IdeleGroup_continuous_infiniteEmbedding
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_3f.hex_5c.Thm_GroundTheory_Global_IdeleGroup_ideleModule_infiniteEmbedding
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
import Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
import Theorems.hex_eb.hex_4b.Thm_GroundTheory_Global_RationalSymbol_quotientPositiveRealFactorEquiv_mk
import Theorems.hex_ac.hex_ce.Thm_GroundTheory_Global_RationalSymbol_reciprocityMap_surjective
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_10.hex_d8.Thm_GroundTheory_Global_Subgroup_subset_of_isPreconnected
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_96.hex_a8.Thm_GroundTheory_Global_continuous_artinMap
import Theorems.hex_de.hex_9b.Thm_GroundTheory_Global_continuous_reciprocityMap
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
import Theorems.hex_45.hex_eb.Thm_GroundTheory_Global_restrictAb_eq_of_le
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
import Theorems.hex_49.hex_84.Thm_GroundTheory_LocalField_continuous_restrictAb
import Theorems.hex_ab.hex_f7.Thm_GroundTheory_LocalField_ext_restrictAb
import Theorems.hex_20.hex_2a.Thm_GroundTheory_LocalField_fixingSubgroupHomeomorph_apply
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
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
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup GroundTheory.LocalField
noncomputable section
universe u
instance IdeleClassGroup.normal_connectedComponentOfOne (K : Type*) [Field K] [NumberField K] :
    (Subgroup.connectedComponentOfOne (IdeleClassGroup K)).Normal :=
  ⟨fun n hn g ↦ by rwa [mul_comm g n, mul_inv_cancel_right]⟩
section Path
variable {K : Type*} [Field K] [NumberField K]
theorem IdeleGroup.exists_continuous_ideleModule_eq_exp (w : InfinitePlace K) :
    ∃ γ : ℝ → IdeleGroup K, Continuous γ ∧ γ 0 = 1 ∧
      ∀ t, (IdeleGroup.ideleModule K (γ t) : ℝ) = Real.exp t := by
  rcases w.isReal_or_isComplex with hw | hw
  · let u : ℝ → ℝˣ := fun t ↦ Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
    have hu : Continuous u := Units.isEmbedding_val₀.isInducing.continuous_iff.2 Real.continuous_exp
    have hu0 : u 0 = 1 := Units.ext (by simp [u])
    refine ⟨fun t ↦ infiniteEmbedding w (realUnitsHom hw (u t)),
      (continuous_infiniteEmbedding w).comp ((realUnitsHom hw).continuous.comp hu), ?_, fun t ↦ ?_⟩
    · simp only [hu0, map_one]
    · rw [ideleModule_infiniteEmbedding]
      let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      have hval : ((realUnitsHom hw (u t) : (w.Completion)ˣ) : w.Completion) = e.symm (Real.exp t) :=
        rfl
      have hn : ‖e.symm (Real.exp t)‖ = ‖e (e.symm (Real.exp t))‖ := by
        rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
        exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
          (map_zero _) _).symm
      rw [hval, hn, RingEquiv.apply_symm_apply, Real.norm_of_nonneg (Real.exp_pos t).le]
      simp [InfinitePlace.mult, hw]
  · let u : ℝ → ℂˣ := fun t ↦ Units.mk0 ((Real.exp (t / 2) : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
    have hu : Continuous u := Units.isEmbedding_val₀.isInducing.continuous_iff.2
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const 2)))
    have hu0 : u 0 = 1 := Units.ext (by simp [u])
    refine ⟨fun t ↦ infiniteEmbedding w (complexUnitsHom hw (u t)),
      (continuous_infiniteEmbedding w).comp ((complexUnitsHom hw).continuous.comp hu), ?_, fun t ↦ ?_⟩
    · simp only [hu0, map_one]
    · rw [ideleModule_infiniteEmbedding]
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
      have hval : ((complexUnitsHom hw (u t) : (w.Completion)ˣ) : w.Completion) =
          e.symm ((Real.exp (t / 2) : ℝ) : ℂ) :=
        rfl
      have hn : ‖e.symm ((Real.exp (t / 2) : ℝ) : ℂ)‖ = ‖e (e.symm ((Real.exp (t / 2) : ℝ) : ℂ))‖ := by
        rw [InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
        exact ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
          (map_zero _) _).symm
      have hw' : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hw
      rw [hval, hn, RingEquiv.apply_symm_apply, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [InfinitePlace.mult, hw', if_false]
      rw [sq, ← Real.exp_add, add_halves]
theorem IdeleClassGroup.exists_mem_normOneSubgroup_mul_eq (c : IdeleClassGroup K) :
    ∃ d ∈ IdeleClassGroup.normOneSubgroup K, ∃ e ∈ connectedComponent (1 : IdeleClassGroup K),
      c = d * e := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨γ, hγc, hγ0, hγm⟩ := IdeleGroup.exists_continuous_ideleModule_eq_exp w
  set t := Real.log (IdeleClassGroup.ideleModule K c : ℝ)
  set e := IdeleClassGroup.mk K (γ t)
  have he : IdeleClassGroup.ideleModule K e = IdeleClassGroup.ideleModule K c := by
    apply Subtype.ext
    change (IdeleGroup.ideleModule K (γ t) : ℝ) = _
    rw [hγm, Real.exp_log (IdeleClassGroup.ideleModule K c).2]
  refine ⟨c * e⁻¹, ?_, e, ?_, (inv_mul_cancel_right c e).symm⟩
  · change IdeleClassGroup.ideleModule K (c * e⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  · refine (isPreconnected_range ((IdeleClassGroup.continuous_mk K).comp hγc)).subset_connectedComponent
      ⟨0, ?_⟩ ⟨t, rfl⟩
    simp only [Function.comp_apply, hγ0, map_one]
end Path
section Surjective
variable {K : Type u} [Field K] [NumberField K] {Ω : Type u} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
theorem connectedComponent_subset_ker_artinMap :
    connectedComponent (1 : IdeleClassGroup K) ⊆ (artinMap K Ω).ker := fun c hc ↦
  ext_restrictAb fun L _ _ ↦ by
    rw [restrictAb_artinMap, map_one]
    have hopen : IsOpen ((reciprocityMap K L).ker : Set (IdeleClassGroup K)) := by
      rw [MonoidHom.coe_ker]
      exact (isOpen_discrete _).preimage continuous_reciprocityMap
    exact Subgroup.subset_of_isPreconnected _ hopen isPreconnected_connectedComponent
      mem_connectedComponent hc
theorem exists_mem_normOneSubgroup_artinMap_eq (c : IdeleClassGroup K) :
    ∃ d ∈ IdeleClassGroup.normOneSubgroup K, artinMap K Ω d = artinMap K Ω c := by
  obtain ⟨d, hd, e, he, rfl⟩ := IdeleClassGroup.exists_mem_normOneSubgroup_mul_eq c
  refine ⟨d, hd, ?_⟩
  have h := connectedComponent_subset_ker_artinMap (Ω := Ω) he
  rw [SetLike.mem_coe, MonoidHom.mem_ker] at h
  rw [map_mul, h, mul_one]
theorem artinMap_surjective : Function.Surjective (artinMap K Ω) := by
  intro τ
  let N := IdeleClassGroup.normOneSubgroup K
  let f : N → (maximalAbelianExtension K Ω ≃ₐ[K] maximalAbelianExtension K Ω) :=
    fun d ↦ artinMap K Ω d
  have hf : Continuous f := continuous_artinMap.comp continuous_subtype_val
  let t : finiteAbelianExtensions K Ω → Set N := fun L ↦
    have := L.2.1
    have := L.2.2
    {d | restrictAb (L : IntermediateField K Ω) (le_maximalAbelianExtension _) (f d) =
      restrictAb (L : IntermediateField K Ω) (le_maximalAbelianExtension _) τ}
  have hcl : ∀ L, IsClosed (t L) := fun L ↦ by
    have := L.2.1
    have := L.2.2
    exact isClosed_eq ((continuous_restrictAb _ _).comp hf) continuous_const
  have hne : ∀ L, (t L).Nonempty := fun L ↦ by
    have := L.2.1
    have := L.2.2
    obtain ⟨c, hc⟩ := reciprocityMap_surjective (K := K) (L := (L : IntermediateField K Ω))
      (restrictAb (L : IntermediateField K Ω) (le_maximalAbelianExtension _) τ)
    obtain ⟨d, hd, hdc⟩ := exists_mem_normOneSubgroup_artinMap_eq (Ω := Ω) c
    refine ⟨⟨d, hd⟩, ?_⟩
    change restrictAb _ _ (artinMap K Ω d) = _
    rw [hdc, restrictAb_artinMap, hc]
  have hdir : Directed (· ⊇ ·) t := by
    intro L₁ L₂
    have := L₁.2.1
    have := L₁.2.2
    have := L₂.2.1
    have := L₂.2.2
    refine ⟨⟨(L₁ : IntermediateField K Ω) ⊔ L₂, inferInstance, inferInstance⟩, fun d hd ↦ ?_,
      fun d hd ↦ ?_⟩
    · exact restrictAb_eq_of_le (le_maximalAbelianExtension _) le_sup_left hd
    · exact restrictAb_eq_of_le (le_maximalAbelianExtension _) le_sup_right hd
  obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun L ↦ (hcl L).isCompact) hcl
  refine ⟨d, ext_restrictAb fun L _ _ ↦ ?_⟩
  exact Set.mem_iInter.1 hd ⟨L, inferInstance, inferInstance⟩
end Surjective
section Kernel
variable {K : Type u} [Field K] [NumberField K] {Ω : Type u} [Field Ω] [Algebra K Ω]
  [IsAlgClosure K Ω]
theorem IdeleClassGroup.isConnected_preimage_mk_connectedComponent
    (y : IdeleClassGroup K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup K)) :
    IsConnected ((QuotientGroup.mk : IdeleClassGroup K →
      IdeleClassGroup K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup K)) ⁻¹' {y}) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  have h : (QuotientGroup.mk : IdeleClassGroup K →
      IdeleClassGroup K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup K)) ⁻¹'
        {(a : IdeleClassGroup K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup K))} =
      (fun x ↦ a * x) '' connectedComponent (1 : IdeleClassGroup K) := by
    ext x
    rw [Set.image_mul_left, Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, eq_comm,
      QuotientGroup.eq]
    rfl
  rw [h]
  exact isConnected_connectedComponent.image _ (continuous_const_mul a).continuousOn
theorem ker_artinMap :
    (artinMap K Ω).ker = Subgroup.connectedComponentOfOne (IdeleClassGroup K) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  refine le_antisymm (fun c hc ↦ ?_) fun c hc ↦ connectedComponent_subset_ker_artinMap hc
  by_contra hcD
  set D := Subgroup.connectedComponentOfOne (IdeleClassGroup K)
  have hDcl : IsClosed (D : Set (IdeleClassGroup K)) := isClosed_connectedComponent
  let π : IdeleClassGroup K → IdeleClassGroup K ⧸ D := QuotientGroup.mk
  have hπc : Continuous π := continuous_quotient_mk'

  have himage : π '' (IdeleClassGroup.normOneSubgroup K : Set (IdeleClassGroup K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    obtain ⟨c', rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨d, hd, e, he, rfl⟩ := IdeleClassGroup.exists_mem_normOneSubgroup_mul_eq c'
    refine ⟨d, hd, QuotientGroup.eq.2 ?_⟩
    exact (inv_mul_cancel_left d e).symm ▸ he
  have : CompactSpace (IdeleClassGroup K ⧸ D) :=
    ⟨himage ▸ (IdeleClassGroup.isCompact_normOneSubgroup K).image hπc⟩

  have hpre := (QuotientGroup.isQuotientMap_mk D).isCoinducing.preimage_connectedComponent
    IdeleClassGroup.isConnected_preimage_mk_connectedComponent 1
  have hnot : π c ∉ connectedComponent (π 1) := by
    intro h
    have h' : c ∈ π ⁻¹' connectedComponent (π 1) := h
    rw [hpre] at h'
    exact hcD h'
  rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter] at hnot
  push Not at hnot
  obtain ⟨⟨W, hWc, hW1⟩, hcW⟩ := hnot
  replace hW1 : (1 : IdeleClassGroup K ⧸ D) ∈ W := hW1
  obtain ⟨H, hHW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hWc hW1

  let N : Subgroup (IdeleClassGroup K) := (H : Subgroup (IdeleClassGroup K ⧸ D)).comap (QuotientGroup.mk' D)
  have hNopen : IsOpen (N : Set (IdeleClassGroup K)) := H.isOpen.preimage hπc
  have : (H : Subgroup (IdeleClassGroup K ⧸ D)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have : N.FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hcN : c ∉ N := fun h ↦ hcW (hHW h)

  obtain ⟨L, _, _, hL⟩ := exists_intermediateField_range_ideleClassNorm_eq_of_finiteIndex (Ω := Ω) N
    hNopen
  apply hcN
  rw [← hL, ← ker_reciprocityMap, MonoidHom.mem_ker, ← restrictAb_artinMap L c,
    MonoidHom.mem_ker.1 hc, map_one]
def artinQuotientEquiv :
    IdeleClassGroup K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup K) ≃ₜ*
      (maximalAbelianExtension K Ω ≃ₐ[K] maximalAbelianExtension K Ω) :=
  have : T2Space (maximalAbelianExtension K Ω ≃ₐ[K] maximalAbelianExtension K Ω) := krullTopology_t2
  have hDcl : IsClosed ((Subgroup.connectedComponentOfOne (IdeleClassGroup K)) :
    Set (IdeleClassGroup K)) := isClosed_connectedComponent
  let e := (QuotientGroup.quotientMulEquivOfEq (ker_artinMap (K := K) (Ω := Ω)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ artinMap_surjective)
  have hc : Continuous e := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have h : (e ∘ QuotientGroup.mk) = artinMap K Ω := funext fun _ ↦ rfl
    rw [h]
    exact continuous_artinMap
  have : CompactSpace (IdeleClassGroup K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup K)) := by
    refine ⟨?_⟩
    have himage : (QuotientGroup.mk : IdeleClassGroup K → IdeleClassGroup K ⧸
        Subgroup.connectedComponentOfOne (IdeleClassGroup K)) ''
          (IdeleClassGroup.normOneSubgroup K : Set (IdeleClassGroup K)) = Set.univ := by
      refine Set.eq_univ_of_forall fun q ↦ ?_
      obtain ⟨c', rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨d, hd, e, he, rfl⟩ := IdeleClassGroup.exists_mem_normOneSubgroup_mul_eq c'
      refine ⟨d, hd, QuotientGroup.eq.2 ?_⟩
      exact (inv_mul_cancel_left d e).symm ▸ he
    exact himage ▸ (IdeleClassGroup.isCompact_normOneSubgroup K).image continuous_quotient_mk'
  { e with
    continuous_toFun := hc
    continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }
end Kernel
end
end GroundTheory.Global


