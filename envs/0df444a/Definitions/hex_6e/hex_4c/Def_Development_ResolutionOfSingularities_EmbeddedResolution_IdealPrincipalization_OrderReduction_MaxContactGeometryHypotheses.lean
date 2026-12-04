-- Prove2me | Definitions.hex_6e.hex_4c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:06:48.727868+00:00
-- url     : https://prove2.me/theorems/6e4c4d27-8ed1-50da-8aa3-04f83e2be776
-- title:
--   Max Contact Geometry Hypotheses
-- statement:
--   Definitions and structural lemmas for Max Contact Geometry Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/MaxContactGeometryHypotheses.lean

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_48.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupSeqComparison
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
def MaxContactHypersurfacesEtaleEquivalent : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    IsMaxContactInvariant k p A μ →
    (∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      InStrictNormalCrossingPosition p (H₁ :: N) → InStrictNormalCrossingPosition p (H₂ :: N) →
      IsMaxContactHypersurface k p A μ H₁ → IsMaxContactHypersurface k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        orderAtLeastLocus A μ ⊆ Set.range ψ₁.base ∧
        orderAtLeastLocus A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@maxContactIdeal k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@maxContactIdeal k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂
def ExistsMaxContactControlledTransforms : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : MarkedSequenceOfBlowups q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.schemeAt i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.schemeAt i).IdealSheafData,
        (((u.center i).support : Set ↥(u.schemeAt i)) ⊆ ((J.support : Set ↥(u.schemeAt i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.schemeAt i).IdealSheafData,
        c 0 = (maxContactIdeal k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          Blowup.exceptionalIdeal (u.transitionMapSucc i) (u.center i) * c (i + 1) =
            (c i).comap (u.transitionMapSucc i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)
namespace OrderReduction
structure OrderReductionHypotheses : Prop where
  maxContactChain : ExistsMaxContactControlledTransforms.{u}
  center_mem_coSupport : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → ∀ (s : T.SequenceOfBlowups) (i : ℕ),
    i < s.length → ∀ x : ↥(s.schemeAt i),
      x ∈ (((s.center i).support : Set ↥(s.schemeAt i))) →
      (s.projectionToBase i).base x ∈ orderAtLeastLocus T.ideal T.mult
  dBalanced_comap : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      IsDerivBalanced T.base T.structMap T.ideal T.mult →
      IsDerivBalanced T.base q (T.ideal.comap h) T.mult
  schemeDim_le_of_etale : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → krullDimSucc V ≤ krullDimSucc P
  isLocallyNoetherian_obj : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → ∀ (s : T.SequenceOfBlowups) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.schemeAt i)
  lifting : BlowupLiftEqOnControlledTransform.{u}
  smooth_center_radical : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  etaleEqualization : MaxContactHypersurfacesEtaleEquivalent.{u}
  isStrictPullbackSeq : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : SequenceOfBlowups X')
      (s : SequenceOfBlowups X), IsPullbackBlowupSequence φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.schemeAt i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.schemeAt i))),
        (s.projectionToBase i).base x ∈ Set.range φ.base) →
      IsStrictPullbackBlowupSeq φ s' s
  valid_pullbackAlong : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structMap = q → (T.pullbackAlong Y q h).IsAdmissible
end OrderReduction
end FunctorialResolution.EmbeddedResolution
end


