-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.orderAtLeastLocus_succ_subset_preimage_blowupMorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:34:50.109578+00:00
-- url     : https://prove2.me/submissions/024f95cc-b863-4bb9-b18e-dc64eb64337b

import Mathlib
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5d.hex_71.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderAlongBlowupSequence
import Theorems.hex_96.hex_5d.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_subset_preimage_of_isBlowupAlongIdealSheaf
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups
namespace FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups
theorem _root_.solution (hgeom : OrderAtComapOffExceptionalLocus.{u})
    (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups)
    (hval : ∀ i ≤ s.toSequenceOfBlowups.length, (T.transformAt s i).IsAdmissible)
    (i : ℕ) (hi : i < s.toSequenceOfBlowups.length) (c : ℕ) (hc : c ≤ T.mult) :
    orderAtLeastLocus (s.ideal (i + 1)) c ⊆
      ⇑(s.toSequenceOfBlowups.transitionMapSucc i) ⁻¹' orderAtLeastLocus (s.ideal i) c := by
  have hvi := hval i (le_of_lt hi)
  exact orderAtLeastLocus_subset_preimage_of_isBlowupAlongIdealSheaf hgeom (T.transformAt s i) hvi
    (s.toSequenceOfBlowups.center i) (s.toSequenceOfBlowups.schemeAt (i + 1)) (s.toSequenceOfBlowups.transitionMapSucc i)
    (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism i hi) (s.ideal i) T.mult (s.center_order i hi)
    (s.ideal (i + 1)) (s.ideal_succ i hi) c hc
end FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups
