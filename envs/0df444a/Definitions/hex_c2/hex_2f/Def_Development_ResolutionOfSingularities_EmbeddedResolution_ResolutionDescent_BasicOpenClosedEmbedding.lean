-- Prove2me | Definitions.hex_c2.hex_2f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BasicOpenClosedEmbedding
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BasicOpenClosedEmbedding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:39:16.036917+00:00
-- url     : https://prove2.me/theorems/c22f29df-42c0-56dc-88cc-3544d0aa63db
-- title:
--   Basic Open Closed Embedding
-- statement:
--   Definitions and structural lemmas for Basic Open Closed Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/BasicOpenClosedEmbedding.lean

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_37.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AffineSpaceCoordinates
import Definitions.hex_22.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCoordinateCodimension
import Definitions.hex_b3.hex_e3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCoordinateCodimensionPullback
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_56.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceOrigin
import Definitions.hex_2c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceZeroSection
import Definitions.hex_d6.hex_a8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceProduct
import Definitions.hex_37.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceChartPresentation
import Definitions.hex_c0.hex_75.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceLinearEmbeddings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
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
import Theorems.hex_0f.hex_45.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_succ
import Theorems.hex_a8.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedCoprod_zero
import Theorems.hex_cf.hex_93.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_center
import Theorems.hex_3d.hex_71.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_length
import Theorems.hex_48.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_inducedBlowups_tower
import Theorems.hex_02.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_succ
import Theorems.hex_ec.hex_88.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_zero
import Theorems.hex_8e.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedResolutionRule_toAffineResolutionRule_apply
import Theorems.hex_42.hex_18.Thm_FunctorialResolution_EmbeddedResolution_EmbeddingDatum_ofClosedImmersionAffineSpace_ambient
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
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
import Theorems.hex_05.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_depth
import Theorems.hex_ec.hex_6f.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_indices
import Theorems.hex_0b.hex_60.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_order
import Theorems.hex_10.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_sortedIndices
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_a0.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_trans
import Theorems.hex_4f.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChangeTowerObjZeroIso_hom
import Theorems.hex_90.hex_85.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_blowupMorphism
import Theorems.hex_1a.hex_30.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_center
import Theorems.hex_85.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_isoObjZero_hom
import Theorems.hex_7d.hex_44.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_length
import Theorems.hex_16.hex_54.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_schemeAt
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_6c.hex_02.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInl_comp_projLeft
import Theorems.hex_bc.hex_57.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInl_comp_projLeft_assoc
import Theorems.hex_34.hex_f1.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInrEmbedding_comp_projRight
import Theorems.hex_1d.hex_f5.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInrEmbedding_comp_projRight_assoc
import Theorems.hex_7c.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_center
import Theorems.hex_a0.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_length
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
import Theorems.hex_09.hex_52.Thm_FunctorialResolution_EmbeddedResolution_homOfSumCoords_appTop_coord_inl
import Theorems.hex_27.hex_bf.Thm_FunctorialResolution_EmbeddedResolution_homOfSumCoords_appTop_coord_inr
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_48.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_projLeft_appTop_coord
import Theorems.hex_61.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_projLeft_comp_affineSpaceIndexedByToSpec
import Theorems.hex_50.hex_59.Thm_FunctorialResolution_EmbeddedResolution_projRight_appTop_coord
import Theorems.hex_b9.hex_7d.Thm_FunctorialResolution_EmbeddedResolution_projRight_comp_affineSpaceIndexedByToSpec
import Theorems.hex_0c.hex_9b.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_affineSpaceInl_inr
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_bd.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_inl
import Theorems.hex_ab.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_inr
import Theorems.hex_81.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_symm_inl
import Theorems.hex_d6.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_sumUliftEquivUliftSum_symm_inr
import Theorems.hex_77.hex_e0.Thm_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp_restrict
import Theorems.hex_f9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp_restrict_assoc
import Theorems.hex_fd.hex_90.Thm_P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___assoc_b4097f0d8cfa
import Theorems.hex_ab.hex_e8.Thm_P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___cf7f62e7ba76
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.detachedCoprod_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.inducedBlowups_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedResolutionRule.toAffineResolutionRule_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddingDatum.ofClosedImmersionAffineSpace_ambient
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_depth
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_indices
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_order
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_sortedIndices
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_maxOrderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_orderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChangeTowerObjZeroIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_isoObjZero_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInl_comp_projLeft
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInl_comp_projLeft_assoc
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInrEmbedding_comp_projRight
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInrEmbedding_comp_projRight_assoc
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.homOfSumCoords_appTop_coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.homOfSumCoords_appTop_coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.preimageOpensIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.projLeft_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.projLeft_comp_affineSpaceIndexedByToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.projRight_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.projRight_comp_affineSpaceIndexedByToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_symm_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.sumUliftEquivUliftSum_symm_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.zeroSectionOverOpen_comp_restrict
attribute [local simp] FunctorialResolution.EmbeddedResolution.zeroSectionOverOpen_comp_restrict_assoc
attribute [local simp] P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___assoc_b4097f0d8cfa
attribute [local simp] P2M_FunctorialResolution_EmbeddedResolution_zeroSectionOverOpen_comp___cf7f62e7ba76


set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
abbrev affineSpaceTimesLine (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  affineSpaceIndexedBy k (ULift.{u, 0} (Fin M ⊕ Fin 1))
def lastCoordinate (k : Type u) [Field k] (M : ℕ) :
    ↑((affineSpaceTimesLine k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
@[simp]
theorem lastCoordinate_eq (k : Type u) [Field k] (M : ℕ) :
    lastCoordinate k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl
theorem lastCoordinate_eq_coord (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    lastCoordinate k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl
theorem lastCoordinate_appTop_comp_affineSpaceInl (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ affineSpaceInl k M 1))) (lastCoordinate k M) = 0 := by
  have h1 := pullbackCoord_affineSpaceInl_inr k M 1 (0 : Fin 1)
  rw [pullbackCoord_def] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lastCoordinate_eq, h1, map_zero]
def pullbackAlongProjection (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((affineSpaceTimesLine k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (projLeft k M 1))) G
def pullbackBasicOpen (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (affineSpaceTimesLine k M).Opens :=
  (affineSpaceTimesLine k M).basicOpen (pullbackAlongProjection k M G)
theorem isUnit_appTop_ι_basicOpen {X : Scheme.{u}}
    (f : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) := by
  have h1 : (↑(X.basicOpen f) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) =
      (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f := (Scheme.preimage_basicOpen ..).symm
  have h2 : (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  have hbo := h1.trans h2
  refine RingedSpace.isUnit_of_isUnit_germ
    ((↑(X.basicOpen f) : Scheme.{u}).toLocallyRingedSpace.toRingedSpace) ⊤ _ ?_
  intro x hx
  refine ((↑(X.basicOpen f) : Scheme.{u}).mem_basicOpen
    ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) x hx).mp ?_
  rw [hbo]
  exact Opens.mem_top _
theorem isUnit_appTop_ι_pullbackAlongProjection (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (pullbackAlongProjection k M G)) :=
  isUnit_appTop_ι_basicOpen (pullbackAlongProjection k M G)
def unitOnPullbackBasicOpen (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (isUnit_appTop_ι_pullbackAlongProjection k M G).unit
@[simp]
theorem unitOnPullbackBasicOpen_val (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (unitOnPullbackBasicOpen k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (pullbackAlongProjection k M G) :=
  IsUnit.unit_spec _
theorem appTop_comp_projLeft_coord (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ projLeft k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, projLeft_appTop_coord]
theorem exists_replaceLastCoord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(pullbackBasicOpen k M G) : Scheme.{u}) ⟶ affineSpaceTimesLine k M,
      f ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (pullbackBasicOpen k M G).ι ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          pullbackCoord f ⟨Sum.inl a⟩ = pullbackCoord (pullbackBasicOpen k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (lastCoordinate k M) = s ∧
      f ≫ projLeft k M 1 = (pullbackBasicOpen k M G).ι ≫ projLeft k M 1 := by
  obtain ⟨f, hover, hcoord⟩ :
      ∃ f : (↑(pullbackBasicOpen k M G) : Scheme.{u}) ⟶ affineSpaceTimesLine k M,
        f ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (pullbackBasicOpen k M G).ι ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  pullbackCoord (pullbackBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((pullbackBasicOpen k M G).ι ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              pullbackCoord (pullbackBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, hover, ?_, ?_, ?_⟩
  · intro a
    exact (pullbackCoord_def f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (hcoord (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact hcoord (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ projLeft k M 1) ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M)) =
          ((pullbackBasicOpen k M G).ι ≫ projLeft k M 1) ≫
            affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, projLeft_comp_affineSpaceIndexedByToSpec, hover]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (appTop_comp_projLeft_coord k M f j).trans
        ((hcoord (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((pullbackCoord_def (pullbackBasicOpen k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (appTop_comp_projLeft_coord k M (pullbackBasicOpen k M G).ι j).symm))
def replaceLastCoord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(pullbackBasicOpen k M G) : Scheme.{u}) ⟶ affineSpaceTimesLine k M :=
  (exists_replaceLastCoord k M G s).choose
theorem replaceLastCoord_comp_affineSpaceIndexedByToSpec (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    replaceLastCoord k M G s ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (pullbackBasicOpen k M G).ι ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_replaceLastCoord k M G s).choose_spec.1
theorem pullbackCoord_replaceLastCoord_inl (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    pullbackCoord (replaceLastCoord k M G s) ⟨Sum.inl a⟩ =
      pullbackCoord (pullbackBasicOpen k M G).ι ⟨Sum.inl a⟩ :=
  (exists_replaceLastCoord k M G s).choose_spec.2.1 a
theorem replaceLastCoord_appTop_lastCoordinate (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (replaceLastCoord k M G s))) (lastCoordinate k M) = s :=
  (exists_replaceLastCoord k M G s).choose_spec.2.2.1
@[simp]
theorem replaceLastCoord_comp_projLeft (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    replaceLastCoord k M G s ≫ projLeft k M 1 = (pullbackBasicOpen k M G).ι ≫ projLeft k M 1 :=
  (exists_replaceLastCoord k M G s).choose_spec.2.2.2
@[simp]
theorem replaceLastCoord_comp_projLeft_assoc (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : affineSpaceIndexedBy k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    replaceLastCoord k M G s ≫ projLeft k M 1 ≫ g = (pullbackBasicOpen k M G).ι ≫ projLeft k M 1 ≫ g := by
  rw [← Category.assoc, replaceLastCoord_comp_projLeft, Category.assoc]
theorem mem_pullbackBasicOpen_iff (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(affineSpaceTimesLine k M)) :
    y ∈ pullbackBasicOpen k M G ↔
      (projLeft k M 1).base y ∈ (affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (affineSpaceTimesLine k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (projLeft k M 1) G)))
theorem exists_comp_ι_eq_replaceLastCoord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(pullbackBasicOpen k M G) : Scheme.{u}) ⟶ (↑(pullbackBasicOpen k M G) : Scheme.{u}),
      g ≫ (pullbackBasicOpen k M G).ι = replaceLastCoord k M G s := by
  have hrange : Set.range (replaceLastCoord k M G s).base ⊆
      Set.range (pullbackBasicOpen k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (projLeft k M 1).base ((replaceLastCoord k M G s).base x) =
        (projLeft k M 1).base ((pullbackBasicOpen k M G).ι.base x) :=
      congrArg (fun f : (↑(pullbackBasicOpen k M G) : Scheme.{u}) ⟶
          affineSpaceIndexedBy k (ULift.{u, 0} (Fin M)) => f.base x)
        (replaceLastCoord_comp_projLeft k M G s)
    have hx : (pullbackBasicOpen k M G).ι.base x ∈ pullbackBasicOpen k M G := by
      have h0 : (pullbackBasicOpen k M G).ι.base x ∈ Set.range (pullbackBasicOpen k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (mem_pullbackBasicOpen_iff k M G ((pullbackBasicOpen k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (mem_pullbackBasicOpen_iff k M G ((replaceLastCoord k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (pullbackBasicOpen k M G).ι (replaceLastCoord k M G s) hrange,
    IsOpenImmersion.lift_fac (pullbackBasicOpen k M G).ι (replaceLastCoord k M G s) hrange⟩
def shiftLastCoord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(pullbackBasicOpen k M G) : Scheme.{u}) ⟶ (↑(pullbackBasicOpen k M G) : Scheme.{u}) :=
  (exists_comp_ι_eq_replaceLastCoord k M G s).choose
@[simp]
theorem shiftLastCoord_comp_ι (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    shiftLastCoord k M G s ≫ (pullbackBasicOpen k M G).ι = replaceLastCoord k M G s :=
  (exists_comp_ι_eq_replaceLastCoord k M G s).choose_spec
@[simp]
theorem shiftLastCoord_comp_ι_assoc (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : affineSpaceTimesLine k M ⟶ Z) :
    shiftLastCoord k M G s ≫ (pullbackBasicOpen k M G).ι ≫ g = replaceLastCoord k M G s ≫ g := by
  rw [← Category.assoc, shiftLastCoord_comp_ι]
theorem appTop_surjective_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2
theorem exists_appTop_eq_of_isClosedImmersion (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  appTop_surjective_of_isAffine ρ F
def globalSectionLift (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (exists_appTop_eq_of_isClosedImmersion k M ρ F).choose
@[simp]
theorem appTop_globalSectionLift (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (globalSectionLift k M ρ F) = F :=
  (exists_appTop_eq_of_isClosedImmersion k M ρ F).choose_spec
theorem pullbackAlongProjection_eq (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    pullbackAlongProjection k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (projLeft k M 1))) G :=
  rfl
theorem replaceLastCoord_appTop_pullbackAlongProjection (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (replaceLastCoord k M G s))) (pullbackAlongProjection k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (pullbackAlongProjection k M G) := by
  rw [pullbackAlongProjection_eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, replaceLastCoord_comp_projLeft]
theorem shiftLastCoord_appTop_unitOnPullbackBasicOpen_val (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (shiftLastCoord k M G s))) ((unitOnPullbackBasicOpen k M G).val) =
      (unitOnPullbackBasicOpen k M G).val := by
  rw [unitOnPullbackBasicOpen_val, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, shiftLastCoord_comp_ι,
    replaceLastCoord_appTop_pullbackAlongProjection]
theorem shiftLastCoord_appTop_unitOnPullbackBasicOpen_inv_val (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (shiftLastCoord k M G s))) (((unitOnPullbackBasicOpen k M G)⁻¹).val) =
      ((unitOnPullbackBasicOpen k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (shiftLastCoord k M G s)))
      (((unitOnPullbackBasicOpen k M G)⁻¹).val) * (unitOnPullbackBasicOpen k M G).val = 1 := by
    rw [← shiftLastCoord_appTop_unitOnPullbackBasicOpen_val k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm
theorem shiftLastCoord_comp_shiftLastCoord (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (shiftLastCoord k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (lastCoordinate k M)) :
    shiftLastCoord k M G s ≫ shiftLastCoord k M G t = 𝟙 _ := by
  rw [← cancel_mono (pullbackBasicOpen k M G).ι, Category.assoc, shiftLastCoord_comp_ι, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (shiftLastCoord k M G s ≫ replaceLastCoord k M G t) ≫
        affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (pullbackBasicOpen k M G).ι ≫ affineSpaceIndexedByToSpec k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, replaceLastCoord_comp_affineSpaceIndexedByToSpec, ← Category.assoc, shiftLastCoord_comp_ι,
        replaceLastCoord_comp_affineSpaceIndexedByToSpec]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← pullbackCoord_def (replaceLastCoord k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        pullbackCoord_replaceLastCoord_inl,
        pullbackCoord_def (pullbackBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, shiftLastCoord_comp_ι,
        ← pullbackCoord_def (replaceLastCoord k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        pullbackCoord_replaceLastCoord_inl,
        pullbackCoord_def (pullbackBasicOpen k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← lastCoordinate_eq_coord k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        replaceLastCoord_appTop_lastCoordinate, ht]
theorem isIso_shiftLastCoord_lastCoordinate_add_inv (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (shiftLastCoord k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (lastCoordinate k M) +
        ((unitOnPullbackBasicOpen k M G)⁻¹).val)) := by
  refine ⟨⟨shiftLastCoord k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (lastCoordinate k M) -
        ((unitOnPullbackBasicOpen k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply shiftLastCoord_comp_shiftLastCoord
    rw [map_sub, shiftLastCoord_appTop_unitOnPullbackBasicOpen_inv_val, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, shiftLastCoord_comp_ι, replaceLastCoord_appTop_lastCoordinate]
    ring
  · apply shiftLastCoord_comp_shiftLastCoord
    rw [map_add, shiftLastCoord_appTop_unitOnPullbackBasicOpen_inv_val, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, shiftLastCoord_comp_ι, replaceLastCoord_appTop_lastCoordinate]
    ring
theorem exists_isClosedImmersion_pullbackBasicOpen (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ affineSpaceInl k M 1).base).obj (pullbackBasicOpen k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(pullbackBasicOpen k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (pullbackBasicOpen k M G).ι ≫ projLeft k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (pullbackBasicOpen k M G).ι)))
          (lastCoordinate k M * pullbackAlongProjection k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ affineSpaceInl k M 1) ∣_ pullbackBasicOpen k M G) := by
    have hco : IsClosedImmersion (ρ ≫ affineSpaceInl k M 1) := inferInstance
    infer_instance
  have hiso := isIso_shiftLastCoord_lastCoordinate_add_inv k M G
  refine ⟨((ρ ≫ affineSpaceInl k M 1) ∣_ pullbackBasicOpen k M G) ≫
      shiftLastCoord k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι))
        (lastCoordinate k M) + ((unitOnPullbackBasicOpen k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, shiftLastCoord_comp_ι_assoc, replaceLastCoord_comp_projLeft, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, affineSpaceInl_comp_projLeft,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ affineSpaceInl k M 1) ∣_ pullbackBasicOpen k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (lastCoordinate k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact lastCoordinate_appTop_comp_affineSpaceInl k M _
    rw [Category.assoc, shiftLastCoord_comp_ι, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      replaceLastCoord_appTop_lastCoordinate, replaceLastCoord_appTop_pullbackAlongProjection, ← unitOnPullbackBasicOpen_val, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]
theorem exists_isClosedImmersion_basicOpen_pullbackBasicOpen (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(pullbackBasicOpen k M (globalSectionLift k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι ≫ projLeft k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι)))
          (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F)) = 1 := by
  refine exists_isClosedImmersion_pullbackBasicOpen k M ρ (globalSectionLift k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ affineSpaceInl k M 1)))
      (pullbackAlongProjection k M (globalSectionLift k M ρ F)) = F := by
    rw [pullbackAlongProjection_eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      affineSpaceInl_comp_projLeft, Category.comp_id, appTop_globalSectionLift]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ affineSpaceInl k M 1)
      (pullbackAlongProjection k M (globalSectionLift k M ρ F))).symm
def basicOpenToPullbackBasicOpen (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(pullbackBasicOpen k M (globalSectionLift k M ρ F)) : Scheme.{u}) :=
  (exists_isClosedImmersion_basicOpen_pullbackBasicOpen k M ρ F).choose
theorem isClosedImmersion_basicOpenToPullbackBasicOpen (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basicOpenToPullbackBasicOpen k M ρ F) :=
  (exists_isClosedImmersion_basicOpen_pullbackBasicOpen k M ρ F).choose_spec.1
instance instIsClosedImmersionPadLocalEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basicOpenToPullbackBasicOpen k M ρ F) :=
  isClosedImmersion_basicOpenToPullbackBasicOpen k M ρ F
def basicOpenEmbedding (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ affineSpaceTimesLine k M :=
  basicOpenToPullbackBasicOpen k M ρ F ≫ (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι
theorem appTop_basicOpenEmbedding_lastCoordinate_mul (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (basicOpenEmbedding k M ρ F)))
        (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F)) = 1 :=
  (exists_isClosedImmersion_basicOpen_pullbackBasicOpen k M ρ F).choose_spec.2.2
theorem isUnit_map_of_not_isUnit_map_mul_sub_one {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2
theorem false_of_isUnit_map_zero {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h
theorem isClosed_image_of_isInducing {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSimage : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, hpreimage⟩ := hg.isClosed_iff.1 hC
  have himg : g '' C = D ∩ Set.range g := by
    rw [← hpreimage, Set.image_preimage_eq_inter_range]
  have hEq : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSimage, himg]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSimage, himg]
      exact ⟨hx.1, h2 hx.2⟩
  rw [hEq]
  exact hD.inter hW
theorem isClosedImmersion_basicOpenEmbedding (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basicOpenEmbedding k M ρ F) := by
  have hpre : IsPreimmersion (basicOpenEmbedding k M ρ F) := by
    show IsPreimmersion (basicOpenToPullbackBasicOpen k M ρ F ≫ (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (basicOpenEmbedding k M ρ F)))
      (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, appTop_basicOpenEmbedding_lastCoordinate_mul, sub_self]
  have hind : Topology.IsInducing (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι.base :=
    (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (basicOpenToPullbackBasicOpen k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (basicOpenToPullbackBasicOpen k M ρ F)).isClosed_range
  have heq : Set.range (basicOpenEmbedding k M ρ F).base =
      (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι.base '' Set.range (basicOpenToPullbackBasicOpen k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(basicOpenToPullbackBasicOpen k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((affineSpaceTimesLine k M).basicOpen
      (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1) : (affineSpaceTimesLine k M).Opens) :
        Set ↥(affineSpaceTimesLine k M))ᶜ) :=
    ((affineSpaceTimesLine k M).basicOpen
      (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (basicOpenEmbedding k M ρ F).base ⊆
      ((((affineSpaceTimesLine k M).basicOpen
        (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1) : (affineSpaceTimesLine k M).Opens) :
          Set ↥(affineSpaceTimesLine k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (basicOpenEmbedding k M ρ F) ⁻¹ᵁ ((affineSpaceTimesLine k M).basicOpen
        (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (basicOpenEmbedding k M ρ F)))
          (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact false_of_isUnit_map_zero _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((affineSpaceTimesLine k M).basicOpen
      (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1) : (affineSpaceTimesLine k M).Opens) :
        Set ↥(affineSpaceTimesLine k M))ᶜ) ⊆ Set.range (pullbackBasicOpen k M (globalSectionLift k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (affineSpaceTimesLine k M).basicOpen
        (lastCoordinate k M * pullbackAlongProjection k M (globalSectionLift k M ρ F) - 1) := hx
    rw [(affineSpaceTimesLine k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (affineSpaceTimesLine k M).basicOpen (pullbackAlongProjection k M (globalSectionLift k M ρ F)) := by
      rw [(affineSpaceTimesLine k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact isUnit_map_of_not_isUnit_map_mul_sub_one _ (lastCoordinate k M)
        (pullbackAlongProjection k M (globalSectionLift k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact isClosed_image_of_isInducing _ hind _ _ heq hC _ hW h1 h2
instance instIsClosedImmersionLocalizationEmb (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basicOpenEmbedding k M ρ F) :=
  isClosedImmersion_basicOpenEmbedding k M ρ F
noncomputable def lastCoordinateAddInvUnit (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(pullbackBasicOpen k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (pullbackBasicOpen k M G).ι)) (lastCoordinate k M) +
    ((unitOnPullbackBasicOpen k M G)⁻¹).val
end FunctorialResolution.EmbeddedResolution
end


