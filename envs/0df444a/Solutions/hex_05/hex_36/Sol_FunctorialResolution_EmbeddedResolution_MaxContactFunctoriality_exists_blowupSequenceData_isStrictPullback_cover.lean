-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.exists_blowupSequenceData_isStrictPullback_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:20:30.876459+00:00
-- url     : https://prove2.me/submissions/6f3c3088-aa54-4ee9-8141-8864ef17f0cb

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_fe.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_StrictPullbackBlowupSeq
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_74.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactResolution
import Theorems.hex_30.hex_a0.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_isMarked_balancedTunedIdeal_iff_and_orderAtLeastLocus_eq
import Theorems.hex_80.hex_29.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_exists_descendStrictPullback_eq_some
import Theorems.hex_fd.hex_a6.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_isStrictPullbackBlowupSeq_of_descendStrictPullback_eq_some
import Theorems.hex_ad.hex_02.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_reduceOrder_eq_toMarkedSequence
import Theorems.hex_5d.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_OrderReductionHypotheses_orderAtLeastLocus_ne_empty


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
open FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
variable (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
  (B : PrincipalizationAssignment.{u})
namespace FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
theorem _root_.solution (hstar : CoverSequenceProperties hinv P A)
    (hd : DescentHypotheses hinv P A B) (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) :
    ∃ (d : BlowupSequenceData T.scheme)
      (hm : d.IsMarked T.structMap T.ideal T.mult T.boundary),
      IsStrictPullbackBlowupSeq
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid)
          (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid hinv
            (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toBlowupSequenceData.toSequenceOfBlowups
          d.toSequenceOfBlowups ∧
        maxContactPrincipalization hinv A T =
          (d.toMarkedBlowupSequenceData T.structMap T.ideal T.mult T.boundary hm).toMarkedSequenceOfBlowups := by
  obtain ⟨d0, hpb0⟩ := hstar.descends (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : BlowupSequenceData (MaxContactReduction.dropTrivialBoundary T).scheme,
        MaxContactReduction.descendStrictPullback (MaxContactReduction.dropTrivialBoundary T)
            (MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid)
            (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid)
            (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid hinv
              (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))) = some e :=
    MaxContactCoverData.exists_descendStrictPullback_eq_some _ _ ⟨d0, hpb0⟩
  have hpb : IsStrictPullbackBlowupSeq
      (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid)
      (MaxContactCoverData.coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid hinv
        (lowerDimensionalFamily A (MaxContactReduction.dropTrivialBoundary T))).toBlowupSequenceData.toSequenceOfBlowups d.toSequenceOfBlowups :=
    MaxContactCoverData.isStrictPullbackBlowupSeq_of_descendStrictPullback_eq_some _ _ hdesc
  have hm0 : d.IsMarked (MaxContactReduction.dropTrivialBoundary T).structMap
      (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd).valid)
      (MaxContactCoverData.tunedMult (MaxContactReduction.dropTrivialBoundary T))
      (MaxContactReduction.dropTrivialBoundary T).boundary :=
    hd.isMarked (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd) d hpb
  have hm1 : d.IsMarked T.structMap T.ideal T.mult (MaxContactReduction.dropTrivialBoundary T).boundary :=
    ((isMarked_balancedTunedIdeal_iff_and_orderAtLeastLocus_eq hinv P A B hd (MaxContactReduction.dropTrivialBoundary T) (h.dropTrivialBoundary hd) d).1).mpr hm0
  have hm : d.IsMarked T.structMap T.ideal T.mult T.boundary :=
    hd.isMarked_of_trim T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact MaxContactCoverData.reduceOrder_eq_toMarkedSequence hinv T (lowerDimensionalFamily A T) h.valid
    h.orderAtLeastLocus_ne_empty (h.dropTrivialBoundary hd).valid d hdesc hm
end FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
