-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback.length_eq_zero_of_orderAtLeastLocus_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:35:43.818048+00:00
-- url     : https://prove2.me/submissions/3ef50399-596c-4f0e-8240-92634d1b60c8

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
import Theorems.hex_c9.hex_39.Thm_FunctorialResolution_EmbeddedResolution_one_le_tuningExponent
import Theorems.hex_63.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_ideal_derivedTriple
import Theorems.hex_79.hex_7a.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_isOrderBoundedByMult_derivedTriple
import Theorems.hex_0b.hex_d1.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_isBalanced_derivedTriple
import Theorems.hex_6a.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_boundary
import Theorems.hex_4a.hex_5b.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_mult
import Theorems.hex_99.hex_f5.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_structureMorphism
import Theorems.hex_88.hex_ee.Thm_FunctorialResolution_EmbeddedResolution_balancedTunedSheaf_eq_top_of_orderAtLeastLocus_eq_empty
import Theorems.hex_4e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_top_eq_empty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_mult



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
namespace FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
theorem _root_.solution (hstar : MaxContactCoverProperties.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : PrincipalizationAssignment.{u}) (hspec : IsBoundaryDivisorReduction P j A B)
    (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissible) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (ndrop : ℕ)
    (hP : P (MaxContactCoverData.derivedTriple S s hft extra ndrop).krullDimSucc)
    (hVc : (MaxContactCoverData.derivedTriple S s hft extra ndrop).IsAdmissible)
    (hj : j < (extra ++ (s.boundary s.length).drop ndrop).length)
    (hempty : orderAtLeastLocus (s.ideal s.length) S.mult = ∅) :
    (A (MaxContactCoverData.derivedTriple S s hft extra ndrop)).toSequenceOfBlowups.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have h := hVc.smooth
    rwa [MaxContactCoverData.derivedTriple_structureMorphism S s hft extra ndrop] at h
  have hftI : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) := hft
  have htuned : tunedIdealAtLength S s hft = ⊤ :=
    balancedTunedSheaf_eq_top_of_orderAtLeastLocus_eq_empty S.base (s.proj s.length ≫ S.structMap)
      (s.ideal s.length) hm hempty
  have hjb : j < (MaxContactCoverData.derivedTriple S s hft extra ndrop).boundary.length := by
    rw [MaxContactCoverData.derivedTriple_boundary S s hft extra ndrop]
    exact hj
  have h1 : (MaxContactCoverData.derivedTriple S s hft extra ndrop).ideal = ⊤ := by
    rw [ideal_derivedTriple S s hft extra ndrop]
    exact htuned
  have hcs : orderAtLeastLocus (MaxContactCoverData.derivedTriple S s hft extra ndrop).ideal
      (MaxContactCoverData.derivedTriple S s hft extra ndrop).mult = ∅ := by
    rw [h1, MaxContactCoverData.derivedTriple_mult S s hft extra ndrop]
    exact orderAtLeastLocus_top_eq_empty _ (one_le_tuningExponent S.mult)
  exact hspec.trivial_of_coSupport_empty _ hVc hP
    (isOrderBoundedByMult_derivedTriple hstar S hV hm hO s hft extra ndrop hVc)
    (isBalanced_derivedTriple hstar S hV hm hO s hft extra ndrop hVc) hjb hcs
end FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
