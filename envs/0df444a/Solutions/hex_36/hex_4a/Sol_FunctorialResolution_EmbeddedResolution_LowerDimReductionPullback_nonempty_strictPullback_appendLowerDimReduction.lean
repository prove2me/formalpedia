-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback.nonempty_strictPullback_appendLowerDimReduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:40:59.061489+00:00
-- url     : https://prove2.me/submissions/5ec06658-aa49-4c8b-bc1f-aa3ac387b975

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_b3.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafBasic
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_4c.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_ConcatComparisonMap
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_8f.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_TunedMarkedBlowupSeq
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_7c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCoverProperties
import Definitions.hex_fe.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_StrictPullbackBlowupSeq
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_ba.hex_be.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrongResolution
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_1c.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_PolynomialCoordinateExtension
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_db.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealEtaleBaseChange
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_c4.hex_9e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_JacobianCriterion
import Definitions.hex_14.hex_fc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_LocalParameters
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_3a.hex_f3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceTransforms
import Definitions.hex_4b.hex_a0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_LowerDimReductionSmoothPullback
import Theorems.hex_7d.hex_56.Thm_FunctorialResolution_EmbeddedResolution_IsStrictPullbackBlowupSeq_of_eq
import Theorems.hex_f8.hex_58.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_boundary_eq_map_comap_pullbackMapAtLength
import Theorems.hex_6a.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_smooth_pullbackMapAtLength
import Theorems.hex_da.hex_f9.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_surjective_pullbackMapAtLength
import Theorems.hex_fc.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_pullbackAlong_derivedTriple_eq
import Theorems.hex_5d.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_07.hex_be.Thm_FunctorialResolution_EmbeddedResolution_IsStrictPullbackBlowupSeq_of_isomorphic_base
import Theorems.hex_ef.hex_10.Thm_FunctorialResolution_EmbeddedResolution_IsStrictPullbackBlowupSeq_of_isomorphic_pullback
import Theorems.hex_2f.hex_c7.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_appendLowerDimReduction_eq_append
import Theorems.hex_0b.hex_d1.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_isBalanced_derivedTriple
import Theorems.hex_79.hex_7a.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_isOrderBoundedByMult_derivedTriple
import Theorems.hex_16.hex_49.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_isStrictPullbackBlowupSeq_append
import Theorems.hex_81.hex_b9.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_append
import Theorems.hex_3a.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_refl
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_58.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_pullbackAlong_boundary
import Theorems.hex_d3.hex_a0.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationAssignment_toSequenceOfBlowups_heq_of_eq
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_a0.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_trans
import Theorems.hex_48.hex_8a.Thm_FunctorialResolution_EmbeddedResolution_isStrictPullbackBlowupSeq_append
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace StrictPullbackBlowupSeq
end StrictPullbackBlowupSeq
namespace MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
end MarkedBlowupSequenceData
namespace LowerDimReductionPullback
variable (S : MarkedIdealWithBoundary.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : MarkedBlowupSequenceData S.structMap S.ideal S.mult S.boundary)
  (t : MarkedBlowupSequenceData (pullbackTriple S g).structMap (pullbackTriple S g).ideal (pullbackTriple S g).mult
      (pullbackTriple S g).boundary)
  (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
private theorem map_comap_append_drop {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E Bd : List X₂.IdealSheafData) (Bd' : List X₁.IdealSheafData) (n : ℕ)
    (h : Bd' = Bd.map (fun A' => A'.comap f)) :
    List.map (fun Dv : X₂.IdealSheafData => Dv.comap f) (E ++ Bd.drop n)
      = List.map (fun Dv : X₂.IdealSheafData => Dv.comap f) E ++ Bd'.drop n := by
  subst h
  rw [List.map_append, List.map_drop]
private theorem isStrictPullbackBlowupSeq_of_isBoundaryDivisorReduction {P : ℕ → Prop} {jj : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hspec : IsBoundaryDivisorReduction P jj A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hP : P T.krullDimSucc)
    (hO : T.IsOrderBoundedByMult)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap) (hD : T.IsBalanced hft)
    (hjb : jj < T.boundary.length)
    (Yv : Scheme.{u}) (q : Yv ⟶ Spec (CommRingCat.of T.base)) (h : Yv ⟶ T.scheme)
    (hsm : AlgebraicGeometry.Smooth h) (hsu : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.structMap = q) (E' : List Yv.IdealSheafData)
    (hbe : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Yv q h).boundary E')
    (htake : List.take (jj + 1) E' = List.take (jj + 1) (T.pullbackAlong Yv q h).boundary)
    (hV2 : ((T.pullbackAlong Yv q h).withBoundary E').IsAdmissible)
    (hP2 : P ((T.pullbackAlong Yv q h).withBoundary E').krullDimSucc)
    (hO2 : ((T.pullbackAlong Yv q h).withBoundary E').IsOrderBoundedByMult)
    (hft2 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.pullbackAlong Yv q h).withBoundary E').structMap)
    (hD2 : ((T.pullbackAlong Yv q h).withBoundary E').IsBalanced hft2)
    (hjb2 : jj < ((T.pullbackAlong Yv q h).withBoundary E').boundary.length) :
    IsStrictPullbackBlowupSeq h (A ((T.pullbackAlong Yv q h).withBoundary E')).toSequenceOfBlowups
      (A T).toSequenceOfBlowups := by
  have := hsm
  have := hsu
  exact hspec.smooth_pullback_strict T hV hP hO hD hjb Yv q h hq E' hbe htake hV2 hP2 hO2 hD2 hjb2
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
variable (S : MarkedIdealWithBoundary.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : MarkedBlowupSequenceData S.structMap S.ideal S.mult S.boundary)
  (t : MarkedBlowupSequenceData (pullbackTriple S g).structMap (pullbackTriple S g).ideal (pullbackTriple S g).mult
      (pullbackTriple S g).boundary)
  (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
namespace FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
theorem _root_.solution [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (hstar : MaxContactCoverProperties.{u}) (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u}) (j : ℕ)
    (hspec : IsBoundaryDivisorReduction P j (A j) B)
    (rc : (S' : MarkedIdealWithBoundary.{u}) → S'.krullDimSucc ≤ T.krullDimSucc → ℕ → S'.SequenceOfBlowups)
    (hrc : ∀ (S' : MarkedIdealWithBoundary.{u}) (h : S'.krullDimSucc ≤ T.krullDimSucc) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pullbackTriple S g).structMap))
    (hV : S.IsAdmissible) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hNs : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (pullbackTriple S g).IsAdmissible)
    (hO' : ∀ x : ↥(pullbackTriple S g).scheme,
      orderAt (pullbackTriple S g).ideal x ≤ (((pullbackTriple S g).mult : ℕ) : ℕ∞))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (MaxContactCoverData.derivedTriple S s hftS extra keep).krullDimSucc ≤ T.krullDimSucc)
    (hP : P (MaxContactCoverData.derivedTriple S s hftS extra keep).krullDimSucc)
    (hVc : (MaxContactCoverData.derivedTriple S s hftS extra keep).IsAdmissible)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ Dv ∈ (s.boundary s.length).take keep,
      orderAtLeastLocus (s.ideal s.length) S.mult ∩ (Dv.support : Set ↥(s.obj s.length)) = ∅)
    (hdim' : (MaxContactCoverData.derivedTriple (pullbackTriple S g) t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep).krullDimSucc ≤ T.krullDimSucc)
    (hP' : P (MaxContactCoverData.derivedTriple (pullbackTriple S g) t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep).krullDimSucc)
    (hVc' : (MaxContactCoverData.derivedTriple (pullbackTriple S g) t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep).IsAdmissible)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap)
      ((t.boundary t.length).drop keep)).length)
    (hsep' : ∀ Dv ∈ (t.boundary t.length).take keep,
      orderAtLeastLocus (t.ideal t.length) (pullbackTriple S g).mult ∩
        (Dv.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (StrictPullbackBlowupSeq g
      (MaxContactReduction.appendLowerDimReduction hinv T rc (pullbackTriple S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap)
        keep j).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.appendLowerDimReduction hinv T rc S s extra keep j).toMarkedSequenceOfBlowups.toSequenceOfBlowups) := by
  have hsm : AlgebraicGeometry.Smooth (pullbackMapAtLength S g s t D) := smooth_pullbackMapAtLength S g s t D
  have hsu : AlgebraicGeometry.Surjective (pullbackMapAtLength S g s t D) := surjective_pullbackMapAtLength S g s t D
  have hmult : (pullbackTriple S g).mult = S.mult :=
    MarkedIdealWithBoundary.pullbackAlong_mult S Y (g ≫ S.structMap) g
  have hm' : 1 ≤ (pullbackTriple S g).mult := le_of_le_of_eq hm hmult.symm
  have hb1 : (MaxContactCoverData.derivedTriple S s hftS extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have hbd : ((MaxContactCoverData.derivedTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
        (pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).structMap)
        (pullbackMapAtLength S g s t D)).boundary
      = comapBoundaryPullback S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (MarkedIdealWithBoundary.pullbackAlong_boundary (MaxContactCoverData.derivedTriple S s hftS extra keep)
        (t.obj t.length)
        (pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).structMap)
        (pullbackMapAtLength S g s t D)).trans ?_
    exact map_comap_append_drop (pullbackMapAtLength S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (boundary_eq_map_comap_pullbackMapAtLength S g s t D hNs hNt)
  have hbe : MarkedIdealWithBoundary.SameNontrivialBoundary
      ((MaxContactCoverData.derivedTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
        (pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).structMap)
        (pullbackMapAtLength S g s t D)).boundary
      (comapBoundaryPullback S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → MarkedIdealWithBoundary.SameNontrivialBoundary L L' := by
      rintro L L' rfl
      exact MarkedIdealWithBoundary.SameNontrivialBoundary.refl L
    exact hrefl _ _ hbd
  have htake : List.take (j + 1) (comapBoundaryPullback S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((MaxContactCoverData.derivedTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
            (pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).structMap)
            (pullbackMapAtLength S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) hbd.symm
  have hkey : ((MaxContactCoverData.derivedTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
        (pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).structMap)
        (pullbackMapAtLength S g s t D)).withBoundary
        (comapBoundaryPullback S g s t D extra ++ (t.boundary t.length).drop keep)
      = MaxContactCoverData.derivedTriple (pullbackTriple S g) t hftT
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep :=
    pullbackAlong_derivedTriple_eq S g s t D hftS hftT extra keep hVc
  have hO1 : (MaxContactCoverData.derivedTriple S s hftS extra keep).IsOrderBoundedByMult :=
    isOrderBoundedByMult_derivedTriple hstar S hV hm hO s hftS extra keep hVc
  have hD1 := isBalanced_derivedTriple hstar S hV hm hO s hftS extra keep hVc
  have hjb1 : j < (MaxContactCoverData.derivedTriple S s hftS extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have hO2' := isOrderBoundedByMult_derivedTriple hstar (pullbackTriple S g) hV' hm' hO' t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep hVc'
  have hD2' := isBalanced_derivedTriple hstar (pullbackTriple S g) hV' hm' hO' t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep hVc'
  have hfacts : ∀ T' : MarkedIdealWithBoundary.{u},
      T' = MaxContactCoverData.derivedTriple (pullbackTriple S g) t hftT
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep →
      T'.IsAdmissible ∧ P T'.krullDimSucc ∧ T'.IsOrderBoundedByMult ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.structMap, T'.IsBalanced hft := by
    rintro T' rfl
    exact ⟨hVc', hP', hO2', hj', fun _ => hD2'⟩
  obtain ⟨hV2, hP2, hO2, hjb2, hD2⟩ := hfacts _ hkey
  have h0 := isStrictPullbackBlowupSeq_of_isBoundaryDivisorReduction hspec (MaxContactCoverData.derivedTriple S s hftS extra keep)
      hVc hP hO1 _ hD1 hjb1 (t.obj t.length)
      (pullbackMapAtLength S g s t D ≫ (MaxContactCoverData.derivedTriple S s hftS extra keep).structMap)
      (pullbackMapAtLength S g s t D) hsm hsu rfl
      (comapBoundaryPullback S g s t D extra ++ (t.boundary t.length).drop keep) hbe htake
      hV2 hP2 hO2 hV2.locallyOfFiniteType (hD2 hV2.locallyOfFiniteType) hjb2
  have hspb : IsStrictPullbackBlowupSeq (pullbackMapAtLength S g s t D)
      (A j (MaxContactCoverData.derivedTriple (pullbackTriple S g) t hftT
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep)).toSequenceOfBlowups
      (A j (MaxContactCoverData.derivedTriple S s hftS extra keep)).toSequenceOfBlowups :=
    IsStrictPullbackBlowupSeq.of_eq (eq_of_heq ((A j).toSequenceOfBlowups_heq_of_eq hkey)) rfl h0
  obtain ⟨hmkS, hSeq, -⟩ := appendLowerDimReduction_eq_append hstar hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep hftS hdim hP hVc hj hsep
  obtain ⟨hmkT, hTeq, -⟩ := appendLowerDimReduction_eq_append hstar hinv T P A B j hspec rc hrc (pullbackTriple S g)
    hV' hm' hO' t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.lastMap) keep
    hftT hdim' hP' hVc' hj' hsep'
  rw [hSeq, hTeq]
  refine ⟨(MarkedBlowupSequenceData.isStrictPullbackBlowupSeq_append g s _ t _ hinv D ?_).toStrictPullbackBlowupSeq⟩
  exact (IsStrictPullbackBlowupSeq.of_eq
    (BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups _ _ _ _ _ hmkT).symm
    (BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups _ _ _ _ _ hmkS).symm
    ((hspb.of_isomorphic_pullback (BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic _).symm).of_isomorphic_base
      (BlowupSequenceData.ofSequenceOfBlowups_toSequenceOfBlowups_isomorphic _).symm)).toStrictPullbackBlowupSeq
end FunctorialResolution.EmbeddedResolution.LowerDimReductionPullback
