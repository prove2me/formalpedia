-- Prove2me | Definitions.hex_b3.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_EmptyPulledBackCenter
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_EmptyPulledBackCenter
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:39:27.675497+00:00
-- url     : https://prove2.me/theorems/b3582206-44de-5f47-8973-8cdd486321e5
-- title:
--   Empty Pulled Back Center
-- statement:
--   Definitions and structural lemmas for Empty Pulled Back Center, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/EmptyPulledBackCenter.lean

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ed.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothPullbackCompatibility
import Definitions.hex_fe.hex_ca.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorFamilyCenters
import Definitions.hex_0a.hex_63.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothBaseChangeOnDivisor
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_28.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Prepend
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
namespace DivisorReduction
structure EmptyPulledBackCenterCompatibility : Prop where
  lowerIdealPre_comap_eq_lowerIdealTop_comap :
    ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissible) (_hO : T.IsOrderBoundedByMult) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (containedComponentsIdeal T j hj).comap h = ⊤ →
      (lowerIdealAfterBlowup T j hj).comap h = (lowerIdealWithoutBlowup T).comap h
  boundaryEquiv_restrictedBoundary_comap_of_center_comap_eq_top :
    ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissible) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (containedComponentsIdeal T j hj).comap h = ⊤ →
      MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((lowerBoundaryWithoutBlowup T).eraseIdx j)))
structure IsPullbackSeqOfEmptyBlowupSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (L : PrincipalizationAssignment.{u}) (j : ℕ) : Prop where
  isPullbackSeq_of_coSupport_empty :
    ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissible) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible →
        (orderAtLeastLocus T.ideal T.mult).Nonempty →
        orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : SequenceOfBlowups Y), B'.length = 0 →
          IsPullbackBlowupSequence h B' (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups)
  isPullbackSeq_of_length_eq_zero :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : SequenceOfBlowups X') (B : SequenceOfBlowups X),
      B'.length = 0 → B.length = 0 → IsPullbackBlowupSequence φ B' B
  isPullbackSeq_ofMarkedSeq :
    ∀ (A B : MarkedIdealWithBoundary.{u}) (φ : A.scheme ⟶ B.scheme) (sA : A.SequenceOfBlowups) (sB : B.SequenceOfBlowups),
      IsPullbackBlowupSequence φ sA.toSequenceOfBlowups sB.toSequenceOfBlowups →
      IsPullbackBlowupSequence φ (MarkedBlowupSequenceData.ofMarkedSequence sA).toBlowupSequenceData.toSequenceOfBlowups
        (MarkedBlowupSequenceData.ofMarkedSequence sB).toBlowupSequenceData.toSequenceOfBlowups
structure RestrictedPrincipalizationSmoothPullback (n : ℕ) (L : PrincipalizationAssignment.{u}) (j : ℕ) : Prop where
  isPullbackSeq_lowerMixed :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (_hdim : T.krullDimSucc ≤ n) (_hO : T.IsOrderBoundedByMult)
      (_hbal : T.IsBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
      (_hBE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible)
      (_hdim' : ((T.pullbackAlong Y q h).withBoundary E').krullDimSucc ≤ n)
      (_hO' : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
      (_hDB' : ((T.pullbackAlong Y q h).withBoundary E').IsBalanced hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (_hcs' : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (_hZ : containedComponentsIdeal T j hj ≠ ⊤)
      (_hZc : (containedComponentsIdeal T j hj).comap h = ⊤)
      (_hZ' : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = ⊤),
      IsPullbackBlowupSequence
        (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
          (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictTwistedToDivisor T j hj)).toSequenceOfBlowups
  isPullbackSeq_lowerTop :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (_hdim : T.krullDimSucc ≤ n) (_hO : T.IsOrderBoundedByMult)
      (_hbal : T.IsBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
      (_hBE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible)
      (_hdim' : ((T.pullbackAlong Y q h).withBoundary E').krullDimSucc ≤ n)
      (_hO' : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
      (_hDB' : ((T.pullbackAlong Y q h).withBoundary E').IsBalanced hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (_hcs' : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (_hZ : containedComponentsIdeal T j hj = ⊤)
      (_hZ' : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = ⊤),
      IsPullbackBlowupSequence
        (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
          (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictToDivisor T j hj)).toSequenceOfBlowups
  isPullbackSeq_lowerPre :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (_hdim : T.krullDimSucc ≤ n) (_hO : T.IsOrderBoundedByMult)
      (_hbal : T.IsBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (_hcs : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
      (_hBE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible)
      (_hdim' : ((T.pullbackAlong Y q h).withBoundary E').krullDimSucc ≤ n)
      (_hO' : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
      (_hDB' : ((T.pullbackAlong Y q h).withBoundary E').IsBalanced hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (_hcs' : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (_hZ : containedComponentsIdeal T j hj ≠ ⊤)
      (_hZc : (containedComponentsIdeal T j hj).comap h ≠ ⊤)
      (_hZ' : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
        (containedComponentsIdeal T j hj).comap h),
      IsPullbackBlowupSequence
        (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
          (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictTwistedToDivisor T j hj)).toSequenceOfBlowups
end DivisorReduction
end FunctorialResolution.EmbeddedResolution
end


