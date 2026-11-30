-- Prove2me | Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:59:04.71034+00:00
-- url     : https://prove2.me/theorems/fb9367c5-e190-528a-afd0-e6b4c6994058
-- title:
--   Valuative Lift Exists Unique
-- statement:
--   Definitions and structural lemmas for Valuative Lift Exists Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
namespace CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
def valC {R : Type} [CommRing R] [IsLocalRing R] (z : Spec (CommRingCat.of R) ⟶ X) :
    X.presheaf.stalk (centre z) ⟶ CommRingCat.of R :=
  Scheme.stalkClosedPointTo z
abbrev val {R : Type} [CommRing R] [IsLocalRing R] (z : Spec (CommRingCat.of R) ⟶ X) :
    X.presheaf.stalk (centre z) →+* R :=
  (valC z).hom
instance {R : Type} [CommRing R] [IsLocalRing R] (z : Spec (CommRingCat.of R) ⟶ X) :
    IsLocalHom (val z) :=
  Scheme.isLocalHom_stalkClosedPointTo' z
def gm (ξ : Spec (CommRingCat.of Ω) ⟶ X) {p : X} (h : genPt ξ ⤳ p) : X.presheaf.stalk p →+* Ω :=
  genMap ξ ⟨p, h⟩
def gpC (ξ : Spec (CommRingCat.of Ω) ⟶ X) : X.presheaf.stalk (genPt ξ) ⟶ CommRingCat.of Ω :=
  Scheme.stalkClosedPointTo ξ
def GoodChart {C : Type} [Field C] (V : ValuationSubring C) (ξ : Spec (CommRingCat.of Ω) ⟶ X) {κ : Type}
    (x : κ → Ω) (zC : Spec (CommRingCat.of C) ⟶ X) (h : genPt ξ ⤳ centre zC) (c : κ) : Prop :=
  x c ≠ 0 ∧ ∀ j, ∃ s : X.presheaf.stalk (centre zC), gm ξ h s = x j / x c ∧ val zC s ∈ V
end CoordExtend
end GlobalTheory.CompanionTheory.Ar


