-- Prove2me | Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
-- name    : Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:46.598918+00:00
-- url     : https://prove2.me/theorems/6057a53c-3b73-49d1-85fc-32fe3f980b2b
-- title:
--   Projective Space Over Spec
-- statement:
--   Definitions and structural lemmas for Projective Space Over Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ProjectiveSpaceOverSpec.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev degreeGrading (R : Type) [CommRing R] (N : ℕ) :
    ℕ → Submodule R (MvPolynomial (Fin (N + 1)) R) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
def projSpace (R : Type) [CommRing R] (N : ℕ) : Scheme.{0} :=
  Proj (degreeGrading R N)
def projSpaceToSpec (R : Type) [CommRing R] (N : ℕ) : projSpace R N ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (degreeGrading R N) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (degreeGrading R N 0)))
def IsProjectiveOver (R : Type) [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) :
    Prop :=
  ∃ (N : ℕ) (i : X ⟶ projSpace R N), IsClosedImmersion i ∧ i ≫ projSpaceToSpec R N = f
def IsQuasiProjectiveOver (R : Type) [CommRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ projSpace R N),
    IsImmersion i ∧ QuasiCompact i ∧ i ≫ projSpaceToSpec R N = f
def IsNormalScheme (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)
def IsIndEtale {A S : Type} [CommRing A] [CommRing S] (φ : A →+* S) : Prop :=
  MorphismProperty.ind.{0} (RingHom.toMorphismProperty @RingHom.Etale) (CommRingCat.ofHom φ)
def IsStrictHenselisation {A S : Type} [CommRing A] [IsLocalRing A] [CommRing S] [IsLocalRing S]
    (φ : A →+* S) : Prop :=
  HenselianLocalRing S ∧ IsSepClosed (ResidueField S) ∧ IsLocalHom φ ∧ IsIndEtale φ
def IsCompletedStrictHenselisation {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    (φ : A →+* R) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (ψ : A →+* S),
    IsStrictHenselisation ψ ∧
      ∃ e : AdicCompletion (maximalIdeal S) S ≃+* R,
        ∀ a : A, e (algebraMap S (AdicCompletion (maximalIdeal S) S) (ψ a)) = φ a
end GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec


