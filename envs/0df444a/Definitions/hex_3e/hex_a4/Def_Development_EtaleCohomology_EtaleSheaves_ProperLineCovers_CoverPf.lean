-- Prove2me | Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:45.398436+00:00
-- url     : https://prove2.me/theorems/3ea4bda0-24a8-500a-8d5d-fa70b506095e
-- title:
--   Cover Pf
-- statement:
--   Definitions and structural lemmas for Cover Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProperLineCovers/CoverPf.lean

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4
def LeafAffCover : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∃ U V : C.Opens, U ⊔ V = ⊤ ∧ IsAffineOpen U ∧ IsAffineOpen V ∧ (U : Set C).Nonempty ∧ (V : Set C).Nonempty
def LeafDedOpen : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∀ W : C.Opens, IsAffineOpen W → (W : Set C).Nonempty →
    ∃ (B : Type) (_ : CommRing B) (_ : IsDedekindDomain B) (_ : Algebra Ω B) (_ : Algebra.FiniteType Ω B),
      Nonempty (W.toScheme ≅ Sp B)
def LeafDedRing : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∀ W : C.Opens, IsAffineOpen W → (W : Set C).Nonempty → IsDedekindDomain Γ(C, W)
def LeafTwoPts : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∃ p p' : C, p ≠ p' ∧ IsClosed ({p} : Set C) ∧ IsClosed ({p'} : Set C)
def LeafComplAffine : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∀ (p : C) (hp : IsClosed ({p} : Set C)), IsAffineOpen (⟨{p}ᶜ, hp.isOpen_compl⟩ : C.Opens)
def LeafDim1 : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∀ W : C.Opens, IsAffineOpen W → (W : Set C).Nonempty → Ring.DimensionLEOne Γ(C, W)
def LeafNormal : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∀ W : C.Opens, IsAffineOpen W → (W : Set C).Nonempty → IsIntegrallyClosed Γ(C, W)
end LateralTheory.E.E4.CurveCut.CoverPf


