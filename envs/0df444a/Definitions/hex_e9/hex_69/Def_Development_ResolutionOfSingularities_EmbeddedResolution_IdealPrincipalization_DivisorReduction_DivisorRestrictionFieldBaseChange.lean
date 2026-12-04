-- Prove2me | Definitions.hex_e9.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorRestrictionFieldBaseChange
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorRestrictionFieldBaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:01:04.285095+00:00
-- url     : https://prove2.me/theorems/e969ef20-e54a-5939-a028-973c812b353b
-- title:
--   Divisor Restriction Field Base Change
-- statement:
--   Definitions and structural lemmas for Divisor Restriction Field Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/DivisorRestrictionFieldBaseChange.lean

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_32.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemoval
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ed.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothPullbackCompatibility
import Definitions.hex_84.hex_56.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_FieldBaseChangeCompatibility
import Definitions.hex_fe.hex_ca.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorFamilyCenters
import Definitions.hex_0a.hex_63.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothBaseChangeOnDivisor
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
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
namespace FunctorialResolution.EmbeddedResolution
namespace DivisorReduction
def StrictPullbackFieldBaseChangeOfDimLT (n : ℕ) (L : PrincipalizationAssignment.{u}) : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → T.krullDimSucc < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange K f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange K f).boundary E' →
      ((T.baseChange K f).withBoundary E').IsAdmissible →
      ((T.baseChange K f).withBoundary E').krullDimSucc < n →
      IsStrictPullbackBlowupSeq (fieldBaseChangeProjection T K f)
        (L ((T.baseChange K f).withBoundary E')).toSequenceOfBlowups (L T).toSequenceOfBlowups
def StrictPullbackSmoothSurjectiveOfDimLT (n : ℕ) (L : PrincipalizationAssignment.{u}) : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → T.krullDimSucc < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.structMap = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible →
        ((T.pullbackAlong Y q h).withBoundary E').krullDimSucc < n →
        IsStrictPullbackBlowupSeq h
          (L ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups (L T).toSequenceOfBlowups
structure DivisorRestrictionFieldBaseChange : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  comap_baseChangeFieldProj_ne_top :
    ∀ (T : MarkedIdealWithBoundary.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (fieldBaseChangeProjection T K f) ≠ ⊤
  lowerTriple_baseChange_comparison :
    ∀ (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData)
      (hjE : j < E'.length)
      (hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.baseChange K f).scheme.IdealSheafData)
      (E₀' : List (T.baseChange K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (fieldBaseChangeProjection T K f))
      (_hE : MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.take (E'.length - 1) (E₀'.eraseIdx j))
        (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChange K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, hjE⟩).subscheme ⟶ ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChange K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        MarkedIdealWithBoundary.SameNontrivialBoundary ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChange K f).boundary E'' ∧
        e ≫ fieldBaseChangeProjection (restrictToBoundaryDivisor T j hj I₀ E₀) K f =
          divisorPullbackMap T j hj I₀ E₀ (T.baseChange K f).scheme (fieldBaseChangeProjection T K f)
            (E'.get ⟨j, hjE⟩) hD ∧
        e ≫ (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChange K f).withBoundary E'').structMap =
          (E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap ∧
        MarkedIdealWithBoundary.SameNontrivialBoundary
          (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.take (E'.length - 1) (E₀'.eraseIdx j)))
          (List.map (fun D => D.comap e) E'') ∧
        (((T.baseChange K f).withSchemeIdealBoundary (E'.get ⟨j, hjE⟩).subscheme
              ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
              (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
                (List.take (E'.length - 1) (E₀'.eraseIdx j)))).IsAdmissible →
          (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChange K f).withBoundary E'').IsAdmissible) ∧
        (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChange K f).withBoundary E'').krullDimSucc =
          ((T.baseChange K f).withSchemeIdealBoundary (E'.get ⟨j, hjE⟩).subscheme
              ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChange K f).structMap)
              (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
                (List.take (E'.length - 1) (E₀'.eraseIdx j)))).krullDimSucc
  lowerIdealTop_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange K f).scheme.IdealSheafData),
      lowerIdealWithoutBlowup ((T.baseChange K f).withBoundary E') =
        (lowerIdealWithoutBlowup T).comap (fieldBaseChangeProjection T K f)
  restrictedBoundaryEmptyCenter_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
      j < E'.length →
      MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.take (E'.length - 1)
          ((lowerBoundaryWithoutBlowup ((T.baseChange K f).withBoundary E')).eraseIdx j))
        (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
          (List.take (T.boundary.length - 1) ((lowerBoundaryWithoutBlowup T).eraseIdx j)))
  lowerIdealPre_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → T.IsOrderBoundedByMult →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange K f).boundary E' →
        ∀ (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
          ((T.baseChange K f).withBoundary E').IsAdmissible →
          containedComponentsIdeal ((T.baseChange K f).withBoundary E') j hjE =
            (containedComponentsIdeal T j hj).comap (fieldBaseChangeProjection T K f) →
          lowerIdealAfterBlowup ((T.baseChange K f).withBoundary E') j hjE =
            (lowerIdealAfterBlowup T j hj).comap (fieldBaseChangeProjection T K f)
  restrictedBoundary_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible → T.IsOrderBoundedByMult →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChange K f).scheme.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange K f).boundary E' →
        ∀ (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChange K f).boundary →
          ((T.baseChange K f).withBoundary E').IsAdmissible →
          containedComponentsIdeal ((T.baseChange K f).withBoundary E') j hjE =
            (containedComponentsIdeal T j hj).comap (fieldBaseChangeProjection T K f) →
          MarkedIdealWithBoundary.SameNontrivialBoundary
            (List.take (E'.length - 1)
              ((lowerBoundaryAfterBlowup ((T.baseChange K f).withBoundary E') j hjE).eraseIdx j))
            (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
              (List.take (T.boundary.length - 1) ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)))
end DivisorReduction
end FunctorialResolution.EmbeddedResolution


