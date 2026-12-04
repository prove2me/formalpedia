-- Prove2me | Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:43:06.124415+00:00
-- url     : https://prove2.me/theorems/6cc68596-77b7-5163-a1fb-d0a54750b3ed
-- title:
--   Descent Hypotheses
-- statement:
--   Definitions and structural lemmas for Descent Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/DescentHypotheses.lean

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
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
import Theorems.hex_4e.hex_83.Thm_FunctorialResolution_EmbeddedResolution_CoSupportTunedSheafEqAndOrderLE_orderLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FunctorialResolution.EmbeddedResolution
namespace MaxContactFunctoriality
@[reducible] def lowerDimensionalFamily (A : ℕ → PrincipalizationAssignment.{u}) (T : MarkedIdealWithBoundary.{u}) :
    ∀ S : MarkedIdealWithBoundary.{u}, S.krullDimSucc ≤ T.krullDimSucc → ℕ → S.SequenceOfBlowups :=
  fun S _ j => A j S
noncomputable def maxContactPrincipalization (hinv : ComapIsoInvariance.{u}) (A : ℕ → PrincipalizationAssignment.{u}) :
    PrincipalizationAssignment.{u} :=
  fun T => MaxContactReduction.reduceOrder hinv T (lowerDimensionalFamily A T)
structure OrderReductionHypotheses (P : ℕ → Prop) (T : MarkedIdealWithBoundary.{u}) : Prop where
  dim_prop : P T.krullDimSucc
  orderLE : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)
  coSupport_nonempty : (orderAtLeastLocus T.ideal T.mult).Nonempty
  valid : T.IsAdmissible
def IsLocalIsomorphism {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)
noncomputable abbrev coverBlowupSequence (hinv : ComapIsoInvariance.{u}) (A : ℕ → PrincipalizationAssignment.{u})
    (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    MarkedBlowupSequenceData (MaxContactCoverData.coverTriple T hv).structMap
      (MaxContactCoverData.coverTriple T hv).ideal (MaxContactCoverData.coverTriple T hv).mult
      (MaxContactCoverData.coverTriple T hv).boundary :=
  MaxContactCoverData.coverMarkedBlowupData T hv hinv (lowerDimensionalFamily A T)
structure CoverSequenceProperties (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) : Prop where
  center_ne_top : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
    ∀ i < (coverBlowupSequence hinv A T h.valid).length,
      (coverBlowupSequence hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T), T.mult = 1 →
    ∀ i < (coverBlowupSequence hinv A T h.valid).length,
      OrderCertificate ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.schemeAt i)
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.projectionToBase i ≫
          (MaxContactCoverData.coverTriple T h.valid).structMap)
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.ideal i) 1
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.boundaryLocus i)
        ((coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.center i)
  descends : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
    ∃ d : BlowupSequenceData T.scheme,
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowups d.toSequenceOfBlowups
  hypersurface : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structMap = q →
      IsSmoothDivisor T.structMap (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.withSchemeIdealBoundary Y q J ([] : List Y.IdealSheafData)).IsAdmissible →
      T.ideal = imageIdealSheaf e J →
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowups
        (A 0 (T.withBoundary [Scheme.Hom.ker e])).toSequenceOfBlowups
  resolves : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
    orderAtLeastLocus ((coverBlowupSequence hinv A T h.valid).ideal (coverBlowupSequence hinv A T h.valid).length)
      (MaxContactCoverData.tunedMult T) = ∅
structure DescentHypotheses (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u}) : Prop where
  tuning : IsMarkedIffBalancedTunedSheaf.{u}
  cert_descend : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      IsLocalIsomorphism g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      OrderCertificate W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      OrderCertificate W p N μ Mem Z
  base_change : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissible → P T.krullDimSucc →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').IsAdmissible →
      P ((T.baseChange L f).withBoundary E').krullDimSucc →
      (∀ x : ↥((T.baseChange L f).withBoundary E').scheme,
        orderAt ((T.baseChange L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsPullbackBlowupSequence (pullback.fst T.structMap (specMapOfFieldHom T.base L f))
        (maxContactPrincipalization hinv A ((T.baseChange L f).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  base_change_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissible → P T.krullDimSucc →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').IsAdmissible →
      P ((T.baseChange L f).withBoundary E').krullDimSucc →
      (∀ x : ↥((T.baseChange L f).withBoundary E').scheme,
        orderAt ((T.baseChange L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsStrictPullbackBlowupSeq (pullback.fst T.structMap (specMapOfFieldHom T.base L f))
        (maxContactPrincipalization hinv A ((T.baseChange L f).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  comp_openImmersion : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme)
      (D : StrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
        (coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowups)
      (i : ℕ) (hi : i ≤ (coverBlowupSequence hinv A T h.valid).length),
      IsLocalIsomorphism
        (D.comp i ((coverBlowupSequence hinv A T h.valid).le_toSequenceOfBlowups_length hi))
  locallyNoetherian : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme),
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowups d.toSequenceOfBlowups →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (coverBlowupSequence hinv A T h.valid).length,
        IsLocallyNoetherian ((coverBlowupSequence hinv A T h.valid).obj i))
  isMarked : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme),
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
        (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData.toSequenceOfBlowups d.toSequenceOfBlowups →
      d.IsMarked T.structMap (MaxContactCoverData.balancedTunedIdeal T h.valid)
        (MaxContactCoverData.tunedMult T) T.boundary
  isMarked_of_trim : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible →
    ∀ (d : BlowupSequenceData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.IsMarked T.structMap I m (MaxContactReduction.dropTrivialBoundary T).boundary →
      d.IsMarked T.structMap I m T.boundary
  order_le : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissible →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.SequenceOfBlowups) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toSequenceOfBlowups.schemeAt i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞)
  smooth_pullback : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissible → P T.krullDimSucc →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').IsAdmissible →
      P ((T.pullbackAlong Y q g).withBoundary E').krullDimSucc →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsPullbackBlowupSequence g
        (maxContactPrincipalization hinv A ((T.pullbackAlong Y q g).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  smooth_pullback_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissible → P T.krullDimSucc →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').IsAdmissible →
      P ((T.pullbackAlong Y q g).withBoundary E').krullDimSucc →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsStrictPullbackBlowupSeq g
        (maxContactPrincipalization hinv A ((T.pullbackAlong Y q g).withBoundary E')).toSequenceOfBlowups
        (maxContactPrincipalization hinv A T).toSequenceOfBlowups
  flat_coverMap : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
      AlgebraicGeometry.Flat (MaxContactCoverData.coverMap T h.valid)
  surjective_coverMap : ∀ (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T),
      AlgebraicGeometry.Surjective (MaxContactCoverData.coverMap T h.valid)
  valid_subst_ker : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structMap = q →
    ∀ J : Y.IdealSheafData, (T.withSchemeIdealBoundary Y q J ([] : List Y.IdealSheafData)).IsAdmissible →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.withSchemeIdealBoundary (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) (imageIdealSheaf ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).IsAdmissible ∧
      (T.withSchemeIdealBoundary (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) (imageIdealSheaf ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).krullDimSucc =
        (T.withSchemeIdealBoundary Y q J ([] : List Y.IdealSheafData)).krullDimSucc
  tunedIdeal_of_mult_one : ∀ (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible), T.mult = 1 →
      MaxContactCoverData.balancedTunedIdeal T hv = T.ideal
  valid_trim : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissible → (MaxContactReduction.dropTrivialBoundary T).IsAdmissible
  valid_withDivisor : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissible → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structMap = q →
      IsSmoothDivisor T.structMap (Scheme.Hom.ker e) →
      (T.withBoundary [Scheme.Hom.ker e]).IsAdmissible
end MaxContactFunctoriality
end FunctorialResolution.EmbeddedResolution


