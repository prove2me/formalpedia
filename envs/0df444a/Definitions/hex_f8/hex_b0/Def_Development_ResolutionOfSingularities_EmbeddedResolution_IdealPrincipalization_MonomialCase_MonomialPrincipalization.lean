-- Prove2me | Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:42:39.877605+00:00
-- url     : https://prove2.me/theorems/f8b00a6b-8b13-5540-9120-af9531ab0e9f
-- title:
--   Monomial Principalization
-- statement:
--   Definitions and structural lemmas for Monomial Principalization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/MonomialPrincipalization.lean

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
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
section
variable {Y : Scheme.{u}}
def intersectionIdeal (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j
def intersectionComponents (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((intersectionIdeal L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((intersectionIdeal L J).support : Set ↥Y) → C' = C}
open Classical in
def orderAlong (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then orderAt I h.genericPoint else 0
def IsCandidateComponent (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ intersectionComponents L J ∧ (m : ℕ∞) ≤ orderAlong I C
def minIndexCard (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), IsCandidateComponent I m L r J C}
def maxCandidateOrder (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : IsCandidateComponent I m L (minIndexCard I m L) J C), orderAlong I C
def IsMaxOrderIndexSet (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, IsCandidateComponent I m L (minIndexCard I m L) J C ∧ orderAlong I C = maxCandidateOrder I m L
def binaryEncode {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))
def maxBinaryCode (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), IsMaxOrderIndexSet I m L J ∧ binaryEncode J = c}
open Classical in
def lexMaxIndices (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), IsMaxOrderIndexSet I m L J ∧ binaryEncode J = maxBinaryCode I m L then
    h.choose
  else ∅
def monomialCenterSet (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    IsCandidateComponent I m L (minIndexCard I m L) (lexMaxIndices I m L) C ∧ orderAlong I C = maxCandidateOrder I m L}
def openSublocusIdeal {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)
open Classical in
def monomialCenter (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : minIndexCard I m L ≠ 0 ∧
      IsOpen (⇑(intersectionIdeal L (lexMaxIndices I m L)).subschemeι.base ⁻¹' monomialCenterSet I m L) then
    openSublocusIdeal (intersectionIdeal L (lexMaxIndices I m L)).subschemeι
      (⇑(intersectionIdeal L (lexMaxIndices I m L)).subschemeι.base ⁻¹' monomialCenterSet I m L) h.2
  else ⊤
end
namespace MarkedBlowupSequenceData
section
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
def centerAtLast (d : MarkedBlowupSequenceData p I m E) : (d.obj d.length).IdealSheafData :=
  monomialCenter (d.ideal d.length) m (d.boundary d.length)
def IsAdmissibleCenter (d : MarkedBlowupSequenceData p I m E) : Prop :=
  centerAtLast d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((centerAtLast d).subschemeι ≫ d.proj d.length ≫ p) ∧
  HasStrictNormalCrossingsWith (d.proj d.length ≫ p) (centerAtLast d) (d.boundary d.length) ∧
  (((centerAtLast d).support : Set ↥(d.obj d.length)) ⊆ orderAtLeastLocus (d.ideal d.length) m) ∧
  (∃ B : (Blowup.blowup (centerAtLast d)).IdealSheafData,
    ((centerAtLast d).comap (Blowup.blowup.proj (centerAtLast d))) ^ m * B =
      (d.ideal d.length).comap (Blowup.blowup.proj (centerAtLast d)))
open Classical in
def blowupAtCenter (hinv : ComapIsoInvariance.{u}) (d : MarkedBlowupSequenceData p I m E) :
    MarkedBlowupSequenceData p I m E :=
  if h : IsAdmissibleCenter d then
    d.append
      (ofSingleBlowup (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (centerAtLast d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d
def monomialBlowupIterate (hinv : ComapIsoInvariance.{u}) (d : MarkedBlowupSequenceData p I m E) :
    ℕ → MarkedBlowupSequenceData p I m E
  | 0 => d
  | (n + 1) => blowupAtCenter hinv (monomialBlowupIterate hinv d n)
def IsStationaryAt (hinv : ComapIsoInvariance.{u}) (d : MarkedBlowupSequenceData p I m E) (n : ℕ) : Prop :=
  (monomialBlowupIterate hinv d (n + 1)).length = (monomialBlowupIterate hinv d n).length
end
end MarkedBlowupSequenceData
section
variable {k : Type u} [Field k] {X : Scheme.{u}}
def monomialBlowupSeq (hinv : ComapIsoInvariance.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : MarkedBlowupSequenceData p I m E :=
  MarkedBlowupSequenceData.monomialBlowupIterate hinv (emptyMarkedBlowupSequenceData p I m E)
    (sInf {n : ℕ | MarkedBlowupSequenceData.IsStationaryAt hinv (emptyMarkedBlowupSequenceData p I m E) n})
end
def monomialPrincipalization (hinv : ComapIsoInvariance.{u}) : PrincipalizationAssignment.{u} :=
  fun T => (monomialBlowupSeq hinv T.structMap T.ideal T.mult T.boundary).toMarkedSequenceOfBlowups
end FunctorialResolution.EmbeddedResolution
end


