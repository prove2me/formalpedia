-- Prove2me | Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LZProperCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:49:53.308884+00:00
-- url     : https://prove2.me/theorems/665f529a-b0f1-5954-85e0-cf66ad5b192f
-- title:
--   LZProper Cut
-- statement:
--   Definitions and structural lemmas for LZProper Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZProperCut.lean

import Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.LineZeroCut
namespace LateralTheory.E.LZProperCut
def LZReduce : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [HenselianLocalRing A] {X : Scheme.{0}}
  (r : X ⟶ Spec (CommRingCat.of A)), IsProper r → ConnectedSpace X → ¬ PreconnectedSpace ↑(pullback r (cpt A)) →
  ∃ (A' : Type) (_ : CommRing A') (_ : IsLocalRing A') (_ : HenselianLocalRing A') (_ : IsNoetherianRing A')
    (X' : Scheme.{0}) (r' : X' ⟶ Spec (CommRingCat.of A')),
    IsProper r' ∧ ConnectedSpace X' ∧ ¬ PreconnectedSpace ↑(pullback r' (cpt A'))
def LZStein : Prop := ∀ (A : Type) [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
  (r : X ⟶ Spec (CommRingCat.of A)), IsProper r →
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Module.Finite A B) (s : X ⟶ Spec (CommRingCat.of B)),
    s ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = r ∧
    (ConnectedSpace X → ConnectedSpace ↑(Spec (CommRingCat.of B))) ∧
    ∀ y : ↑(Spec (CommRingCat.of B)), _root_.IsPreconnected (s.base ⁻¹' {y})
def LZHensFinite : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [HenselianLocalRing A]
  (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B],
  ConnectedSpace ↑(Spec (CommRingCat.of B)) → IsLocalRing B
def LZPreimage : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (B : Type) [CommRing B] [Algebra A B]
  [Module.Finite A B] [IsLocalRing B],
  (Spec.map (CommRingCat.ofHom (algebraMap A B))).base ⁻¹' {IsLocalRing.closedPoint A} = {IsLocalRing.closedPoint B}
def LZFibre : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] {X : Scheme.{0}} (r : X ⟶ Spec (CommRingCat.of A)),
  _root_.IsPreconnected (r.base ⁻¹' {IsLocalRing.closedPoint A}) → PreconnectedSpace ↑(pullback r (cpt A))
end LateralTheory.E.LZProperCut


