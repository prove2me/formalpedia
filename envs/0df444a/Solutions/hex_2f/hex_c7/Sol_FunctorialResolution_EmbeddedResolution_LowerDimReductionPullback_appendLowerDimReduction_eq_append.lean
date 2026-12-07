-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback.appendLowerDimReduction_eq_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:38:20.60222+00:00
-- url     : https://prove2.me/submissions/3e7bff7e-8983-468b-9494-37b3f237f27f

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_b3.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafBasic
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_7c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCoverProperties
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_8f.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_TunedMarkedBlowupSeq
import Theorems.hex_87.hex_8b.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_comap_iso
import Theorems.hex_e3.hex_91.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_iteratedStrictTransform_zero
import Theorems.hex_8a.hex_a3.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_iteratedStrictTransform_succ
import Theorems.hex_b8.hex_87.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_boundary_append
import Theorems.hex_c9.hex_39.Thm_FunctorialResolution_EmbeddedResolution_one_le_tuningExponent
import Theorems.hex_63.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_ideal_derivedTriple
import Theorems.hex_b1.hex_27.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_maxOrderEq_ideal_length_of_nonempty
import Theorems.hex_03.hex_cf.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_length_eq_zero_of_orderAtLeastLocus_eq_empty
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_b4.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_center
import Theorems.hex_9e.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_length
import Theorems.hex_aa.hex_43.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_tower
import Theorems.hex_3f.hex_53.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_succ
import Theorems.hex_ea.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_zero
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_ae.hex_62.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_succ
import Theorems.hex_b9.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_zero
import Theorems.hex_2b.hex_c6.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_succ
import Theorems.hex_9f.hex_aa.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_zero
import Theorems.hex_14.hex_6e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_isoObjZero
import Theorems.hex_8b.hex_37.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_length
import Theorems.hex_88.hex_9f.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_succ
import Theorems.hex_33.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_41.hex_1b.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_append_of_support_disjoint
import Theorems.hex_b1.hex_83.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_of_append
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_c9.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_isMarked_toBlowupSequenceData
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_13.hex_03.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_toBlowupSequenceData_controlledTransform_eq
import Theorems.hex_81.hex_b9.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_append
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_94.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_baseField
import Theorems.hex_a8.hex_e1.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_boundary
import Theorems.hex_1e.hex_05.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_dim
import Theorems.hex_de.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_ideal
import Theorems.hex_c3.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_mult
import Theorems.hex_a3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_scheme
import Theorems.hex_c1.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_structureMorphism
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_a6.hex_df.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_appendLowerDimReduction_eq_concatOfIsMarked
import Theorems.hex_7f.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_concatOfIsMarked_eq_append_of_isMarked
import Theorems.hex_9a.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_baseField
import Theorems.hex_36.hex_d5.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_boundary
import Theorems.hex_72.hex_c8.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_dim
import Theorems.hex_ef.hex_ea.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_ideal
import Theorems.hex_a0.hex_d6.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_mult
import Theorems.hex_6f.hex_72.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_scheme
import Theorems.hex_01.hex_a1.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_structureMorphism
import Theorems.hex_6a.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_boundary
import Theorems.hex_4a.hex_5b.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_mult
import Theorems.hex_14.hex_62.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_scheme
import Theorems.hex_99.hex_f5.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_structureMorphism
import Theorems.hex_9a.hex_1d.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_emptyMarkedSeq_length
import Theorems.hex_0f.hex_05.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_separateBoundary_zero
import Theorems.hex_be.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_baseField
import Theorems.hex_e2.hex_52.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_dim
import Theorems.hex_01.hex_d8.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_ideal
import Theorems.hex_e3.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_mult
import Theorems.hex_62.hex_d2.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_scheme
import Theorems.hex_e8.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_structureMorphism
import Theorems.hex_00.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_iteratedStrictTransform_succ
import Theorems.hex_ed.hex_b9.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_iteratedStrictTransform_zero
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_7c.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_center
import Theorems.hex_a0.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_length
import Theorems.hex_88.hex_ee.Thm_FunctorialResolution_EmbeddedResolution_balancedTunedSheaf_eq_top_of_orderAtLeastLocus_eq_empty
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_4e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_top_eq_empty
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_bf.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_support_strictTransform_subset_preimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_isoObjZero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.emptyMarkedSeq_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.separateBoundary_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_maxOrderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_orderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.exceptionalIdeal_id
attribute [local simp] FunctorialResolution.EmbeddedResolution.idealSheafColon_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.preimageOpensIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.iteratedStrictTransform_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.iteratedStrictTransform_succ
section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace BlowupSequenceData
end BlowupSequenceData
namespace MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
end MarkedBlowupSequenceData
namespace LowerDimReductionPullback
private theorem orderAtLeastLocus_controlledTransform_disjoint_strictTransform (hstar : MaxContactCoverProperties.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupSequenceData X} (hmk : d.IsMarked p I m E)
    (D : X.IdealSheafData) (hD : orderAtLeastLocus I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      orderAtLeastLocus (d.controlledTransform I m i) m ∩ ((d.iteratedStrictTransform i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [BlowupSequenceData.controlledTransform_zero, BlowupSequenceData.iteratedStrictTransform_zero, orderAtLeastLocus_comap_iso,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have hih := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := BlowupSequenceData.pow_exceptionalIdeal_mul_controlledTransform_succ d I m i (hmk.divisible i hilt)
      have hsub := hstar.coSupport_le_preimage (d.map i) (d.center i) (d.isBlowup i hilt)
        (d.controlledTransform I m i) (d.controlledTransform I m (i + 1)) m heq (hmk.center_order i hilt)
      rw [BlowupSequenceData.iteratedStrictTransform_succ] at hx2
      have hmem : ⇑(d.map i) x ∈
          orderAtLeastLocus (d.controlledTransform I m i) m ∩ ((d.iteratedStrictTransform i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          support_strictTransform_subset_preimage (d.map i) (d.center i) (d.iteratedStrictTransform i D) hx2⟩
      rw [hih] at hmem
      simp at hmem
private theorem isMarked_append_of_orderAtLeastLocus_disjoint (hstar : MaxContactCoverProperties.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : BlowupSequenceData X}
    (hmk : d.IsMarked p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, orderAtLeastLocus I m ∩ (D.support : Set ↥X) = ∅) :
    d.IsMarked p I m (L₂ ++ L₃) := by
  refine ⟨hmk.divisible, hmk.center_order, hmk.center_smooth, ?_⟩
  intro i hi
  have h1 := hmk.center_snc i hi
  rw [BlowupSequenceData.boundary_append] at h1
  rw [BlowupSequenceData.boundary_append]
  refine HasStrictNormalCrossingsWith.append_of_support_disjoint (HasStrictNormalCrossingsWith.of_append h1) ?_
  intro D hD
  obtain ⟨D0, hD0, hDeq⟩ := List.mem_map.mp hD
  subst hDeq
  have hdis := orderAtLeastLocus_controlledTransform_disjoint_strictTransform hstar hmk D0 (hsep D0 hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ orderAtLeastLocus (d.controlledTransform I m i) m := hmk.center_order i hi hx2
  have hmem : x ∈ orderAtLeastLocus (d.controlledTransform I m i) m ∩
      ((d.iteratedStrictTransform i D0).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem
private theorem isMarked_of_length_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : BlowupSequenceData X) (hd : d.length = 0) :
    d.IsMarked p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)
private theorem orderAtLeastLocus_controlledTransform_eq_of_length_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : MarkedSequenceOfBlowups p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.toSequenceOfBlowups.length = 0)
    (hempty : orderAtLeastLocus I m = ∅) (hJ : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.toSequenceOfBlowups.length,
      orderAtLeastLocus ((BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).controlledTransform I m i) m =
        orderAtLeastLocus (t.ideal i) n' := by
  have hJempty : orderAtLeastLocus J n' = ∅ := by
    rw [hJ]
    exact orderAtLeastLocus_top_eq_empty n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : orderAtLeastLocus ((BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).controlledTransform I m 0) m = ∅ := by
    rw [BlowupSequenceData.controlledTransform_zero, orderAtLeastLocus_comap_iso, hempty, Set.preimage_empty]
  have h2 : orderAtLeastLocus (t.ideal 0) n' = ∅ := by
    rw [t.ideal_zero, orderAtLeastLocus_comap_iso, hJempty, Set.preimage_empty]
  exact h1.trans h2.symm
private theorem isMarked_and_orderAtLeastLocus_eq_of_balancedTunedSheaf (hstar : MaxContactCoverProperties.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : MaxOrderEq I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (hE₀ : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, orderAtLeastLocus I m ∩ (D.support : Set ↥X) = ∅)
    (t : MarkedSequenceOfBlowups p (balancedTunedSheaf k p I m) (tuningExponent m) (L₁ ++ L₃)) :
    ∃ _hmk : (BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).IsMarked p I m E₀,
      ∀ i ≤ t.toSequenceOfBlowups.length,
        orderAtLeastLocus ((BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).controlledTransform I m i) m =
          orderAtLeastLocus (t.ideal i) (tuningExponent m) := by
  subst hE₀
  have hmarkedIff := hstar.tuning.isMarked_tuned_iff k X p I m hm hmax (L₁ ++ L₃)
    (BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups)
  have hmkW : (BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).IsMarked p (balancedTunedSheaf k p I m) (tuningExponent m)
      (L₁ ++ L₃) := (MarkedBlowupSequenceData.ofMarkedSequence t).isMarked_toBlowupSequenceData
  have hmkI : (BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).IsMarked p I m (L₁ ++ L₃) := hmarkedIff.1.mpr hmkW
  refine ⟨isMarked_append_of_orderAtLeastLocus_disjoint hstar L₂ hmkI hsep, ?_⟩
  intro i hi
  have h2 := hmarkedIff.2.1 hmkI i (by rw [BlowupSequenceData.ofSequenceOfBlowups_length]; exact hi)
  have h3 : (BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).controlledTransform (balancedTunedSheaf k p I m) (tuningExponent m) i =
      t.ideal i :=
    MarkedBlowupSequenceData.toBlowupSequenceData_controlledTransform_eq (MarkedBlowupSequenceData.ofMarkedSequence t) i
      (by rw [MarkedBlowupSequenceData.ofMarkedSequence_length]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => orderAtLeastLocus Z (tuningExponent m)) h3)
end LowerDimReductionPullback
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
namespace FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
theorem _root_.solution (hstar : MaxContactCoverProperties.{u}) (hinv : ComapIsoInvariance.{u})
    (T : MarkedIdealWithBoundary.{u}) (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
    (B : PrincipalizationAssignment.{u}) (j : ℕ) (hspec : IsBoundaryDivisorReduction P j (A j) B)
    (reduce : (S' : MarkedIdealWithBoundary.{u}) → S'.krullDimSucc ≤ T.krullDimSucc → ℕ → S'.SequenceOfBlowups)
    (hrc : ∀ (S' : MarkedIdealWithBoundary.{u}) (h : S'.krullDimSucc ≤ T.krullDimSucc) (i : ℕ), reduce S' h i = A i S')
    (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissible) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (ndrop : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hdim : (MaxContactCoverData.derivedTriple S s hft extra ndrop).krullDimSucc ≤ T.krullDimSucc)
    (hP : P (MaxContactCoverData.derivedTriple S s hft extra ndrop).krullDimSucc)
    (hVc : (MaxContactCoverData.derivedTriple S s hft extra ndrop).IsAdmissible)
    (hj : j < (extra ++ (s.boundary s.length).drop ndrop).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take ndrop,
      orderAtLeastLocus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ hmk :
        (BlowupSequenceData.ofSequenceOfBlowups
            (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups).IsMarked
          (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length),
      MaxContactReduction.appendLowerDimReduction hinv T reduce S s extra ndrop j =
          s.append
            ((BlowupSequenceData.ofSequenceOfBlowups
                (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups).toMarkedBlowupSequenceData
              (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
              (s.boundary s.length) hmk) hinv ∧
        ∀ i ≤ (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups.length,
          orderAtLeastLocus
              ((BlowupSequenceData.ofSequenceOfBlowups
                  (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups).controlledTransform
                (s.ideal s.length) S.mult i) S.mult =
            orderAtLeastLocus ((A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).ideal i)
              (tuningExponent S.mult) := by
  have happend : MaxContactReduction.appendLowerDimReduction hinv T reduce S s extra ndrop j =
      MaxContactReduction.concatOfIsMarked hinv s
        (BlowupSequenceData.ofSequenceOfBlowups (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups) := by
    rw [MaxContactCoverData.appendLowerDimReduction_eq_concatOfIsMarked hinv T reduce S s extra ndrop j hft hdim,
      hrc (MaxContactCoverData.derivedTriple S s hft extra ndrop) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have h := hVc.smooth
    rwa [MaxContactCoverData.derivedTriple_structureMorphism S s hft extra ndrop] at h
  have hftI : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) := hft
  by_cases hempty : orderAtLeastLocus (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups.length = 0 :=
      length_eq_zero_of_orderAtLeastLocus_eq_empty hstar P j (A j) B hspec S hV hm hO s hft extra ndrop hP hVc hj hempty
    have hJtop : (MaxContactCoverData.derivedTriple S s hft extra ndrop).ideal = ⊤ := by
      rw [ideal_derivedTriple S s hft extra ndrop]
      exact balancedTunedSheaf_eq_top_of_orderAtLeastLocus_eq_empty S.base (s.proj s.length ≫ S.structMap)
        (s.ideal s.length) hm hempty
    have hmk : (BlowupSequenceData.ofSequenceOfBlowups
        (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups).IsMarked
        (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length) :=
      isMarked_of_length_eq_zero (s.proj s.length ≫ S.structMap) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((BlowupSequenceData.ofSequenceOfBlowups_length _).trans hlen)
    exact ⟨hmk, happend.trans (MaxContactCoverData.concatOfIsMarked_eq_append_of_isMarked hinv s _ hmk),
      orderAtLeastLocus_controlledTransform_eq_of_length_eq_zero
        (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop))
        (s.ideal s.length) S.mult (tuningExponent S.mult) hlen hempty hJtop
        (one_le_tuningExponent S.mult)⟩
  · have hne : (orderAtLeastLocus (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : MaxOrderEq (s.ideal s.length) S.mult :=
      maxOrderEq_ideal_length_of_nonempty hstar S hV hO s hne
    obtain ⟨hmk, hcos⟩ := isMarked_and_orderAtLeastLocus_eq_of_balancedTunedSheaf hstar (s.proj s.length ≫ S.structMap)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take ndrop)
      ((s.boundary s.length).drop ndrop) (s.boundary s.length)
      (List.take_append_drop ndrop (s.boundary s.length)) hsep
      (A j (MaxContactCoverData.derivedTriple S s hft extra ndrop))
    exact ⟨hmk, happend.trans (MaxContactCoverData.concatOfIsMarked_eq_append_of_isMarked hinv s _ hmk), hcos⟩
end FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
