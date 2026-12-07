-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.DivisorReduction.restrictedEmbedding_comp_blowupMorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:30:42.776498+00:00
-- url     : https://prove2.me/submissions/ec2e192c-7af8-4878-9200-81314ff24d06

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_36.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsSmoothBaseChange
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_bb.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ClopenStrictTransform
import Definitions.hex_36.hex_2f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ControlledTransformRestriction
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a3.hex_f6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ControlledTransformBasic
import Definitions.hex_38.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_AmbientEmbedding
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_3a.hex_f3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceTransforms
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_09.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_RestrictedBlowupEmbedding
import Theorems.hex_07.hex_eb.Thm_P2M_FunctorialResolution_EmbeddedResolution_DivisorReduction_restrictedBlowupMorphism_comp___3e5d1f014213
import Theorems.hex_ab.hex_02.Thm_P2M_FunctorialResolution_EmbeddedResolution_DivisorReduction_restrictedEmbedding_eq___comp_embeddingIntoAmbient_03855747232e
import Theorems.hex_e3.hex_53.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_embeddingIntoAmbient_comp_blowupMorphism
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.DivisorReduction
variable (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictToBoundaryDivisor T j hj I₀ E₀).SequenceOfBlowups)
variable (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (hno : BlowupPreservesNoetherian.{u})
namespace FunctorialResolution.EmbeddedResolution.DivisorReduction
theorem _root_.solution [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (U₀ : (s.toSequenceOfBlowups.schemeAt 0).Opens) (t : ℕ) :
    restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t =
      restrictedBlowupMorphism T j hj I₀ E₀ s U₀ t ≫ restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := embeddingIntoAmbient_comp_blowupMorphism hres hno T j hj I₀ E₀ s hpr t
  have h2 := restrictedBlowupMorphism_comp_ι T j hj I₀ E₀ s U₀ t
  have e1 : restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t =
      (iteratedPreimage T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [restrictedEmbedding_eq_ι_comp_embeddingIntoAmbient]
    exact Category.assoc _ _ _
  have e2 : (iteratedPreimage T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t) =
      (iteratedPreimage T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toSequenceOfBlowups.transitionMapSucc t ≫ embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (iteratedPreimage T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have e3 : (iteratedPreimage T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toSequenceOfBlowups.transitionMapSucc t ≫ embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t) =
      ((iteratedPreimage T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toSequenceOfBlowups.transitionMapSucc t) ≫
        embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have e4 : ((iteratedPreimage T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toSequenceOfBlowups.transitionMapSucc t) ≫
        embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t =
      (restrictedBlowupMorphism T j hj I₀ E₀ s U₀ t ≫ (iteratedPreimage T j hj I₀ E₀ s U₀ t).ι) ≫
        embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have e5 : (restrictedBlowupMorphism T j hj I₀ E₀ s U₀ t ≫ (iteratedPreimage T j hj I₀ E₀ s U₀ t).ι) ≫
        embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t =
      restrictedBlowupMorphism T j hj I₀ E₀ s U₀ t ≫ restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [restrictedEmbedding_eq_ι_comp_embeddingIntoAmbient]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))
end FunctorialResolution.EmbeddedResolution.DivisorReduction
