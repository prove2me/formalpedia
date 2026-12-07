-- Prove2me | Definitions.hex_04.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_RemoveUnitIdeals
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_RemoveUnitIdeals
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:39:35.204879+00:00
-- url     : https://prove2.me/theorems/04349812-0e1b-5d3d-9eb5-1bc0173d4f6e
-- title:
--   Remove Unit Ideals
-- statement:
--   Definitions and structural lemmas for Remove Unit Ideals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/RemoveUnitIdeals.lean

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_36.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsSmoothBaseChange
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
import Definitions.hex_25.hex_fd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemovalBaseChange
import Definitions.hex_32.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemoval
import Definitions.hex_a9.hex_83.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceIsomorphism
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_b3.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafBasic
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_4b.hex_a0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_LowerDimReductionSmoothPullback
import Definitions.hex_6e.hex_4c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_65.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparation
import Definitions.hex_74.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactResolution
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_ba.hex_14.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_IteratedStrictTransformPullback
import Definitions.hex_c1.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_FaithfullyFlatDescent
import Definitions.hex_9f.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCover
import Definitions.hex_7c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCoverProperties
import Definitions.hex_aa.hex_df.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparationBaseChange
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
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
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace MaxContactFunctoriality
def removeUnitIdeals {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))
noncomputable abbrev smoothPullbackTriple (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    MarkedIdealWithBoundary.{u} :=
  (S.pullbackAlong X' (q ≫ S.structMap) q).withBoundary
    (removeUnitIdeals (S.pullbackAlong X' (q ≫ S.structMap) q).boundary)
def LoopCompatibleWithSmoothPullback (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) : Prop :=
  ∀ (_hstar : _root_.FunctorialResolution.EmbeddedResolution.MaxContactCoverProperties.{u}) (_hin : OrderReduction.OrderReductionHypotheses.{u})
    (_hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u})
    (_hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : PrincipalizationAssignment.{u}, (∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) B) →
      IsBoundaryPositionInvariant P A →
      ∀ T T' : MarkedIdealWithBoundary.{u}, P T.krullDimSucc → P T'.krullDimSucc →
        ∀ S : MarkedIdealWithBoundary.{u}, S.IsAdmissible →
          (∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) →
          S.krullDimSucc ≤ T.krullDimSucc →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structMap],
                IsMaxContactHypersurface S.base S.structMap S.ideal S.mult H) →
            InStrictNormalCrossingPosition S.structMap [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (smoothPullbackTriple S q).IsAdmissible →
              (smoothPullbackTriple S q).krullDimSucc ≤ T'.krullDimSucc →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (smoothPullbackTriple S q).structMap],
                  IsMaxContactHypersurface (smoothPullbackTriple S q).base
                    (smoothPullbackTriple S q).structMap (smoothPullbackTriple S q).ideal
                    (smoothPullbackTriple S q).mult (H.comap q)) →
              InStrictNormalCrossingPosition (smoothPullbackTriple S q).structMap [H.comap q] →
              IsPullbackBlowupSequence q
                (MaxContactReduction.reduceAlongHypersurface hinv T' (lowerDimensionalFamily A T') (smoothPullbackTriple S q)
                  (H.comap q)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
                (MaxContactReduction.reduceAlongHypersurface hinv T (lowerDimensionalFamily A T) S H).toMarkedSequenceOfBlowups.toSequenceOfBlowups
def TrivialOnEmptyOrderLocus (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) : Prop :=
  ∀ T : MarkedIdealWithBoundary.{u}, OrderReductionHypotheses P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : SequenceOfBlowups Y),
      t.length = 0 →
      orderAtLeastLocus (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      IsPullbackBlowupSequence g t (maxContactPrincipalization hinv A T).toSequenceOfBlowups
noncomputable abbrev dropTrivialBoundaryPullback (T : MarkedIdealWithBoundary.{u}) {Y : Scheme.{u}}
    (qY : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : MarkedIdealWithBoundary.{u} :=
  ((MaxContactReduction.dropTrivialBoundary T).pullbackAlong Y qY h).withBoundary (removeUnitIdeals E')
end MaxContactFunctoriality
end FunctorialResolution.EmbeddedResolution
end


