-- Prove2me | Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LineZeroCut
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:26.385367+00:00
-- url     : https://prove2.me/theorems/1dcf5573-2de7-5e03-b8b2-69c2c1f33be6
-- title:
--   Line Zero Cut
-- statement:
--   Definitions and structural lemmas for Line Zero Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineZeroCut.lean

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
namespace LateralTheory.E.LineZeroCut
def LZNonempty : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)),
  UniversallyClosed p → Nonempty X → Nonempty ↑(pullback p (cpt A))
def LZDescend : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] {Z L : Scheme.{0}} (u : Z ⟶ L) (l : L ⟶ Spec (CommRingCat.of A)),
  IsIntegralHom u → IsProper l → ¬ PreconnectedSpace ↑(pullback (u ≫ l) (cpt A)) →
  ∃ (Y : Scheme.{0}) (v : Z ⟶ Y) (r : Y ⟶ Spec (CommRingCat.of A)),
    IsProper r ∧ Surjective v ∧ v ≫ r = u ≫ l ∧ ¬ PreconnectedSpace ↑(pullback r (cpt A))
def LZProper : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [HenselianLocalRing A] {X : Scheme.{0}}
  (r : X ⟶ Spec (CommRingCat.of A)), IsProper r → ConnectedSpace X → PreconnectedSpace ↑(pullback r (cpt A))
end LateralTheory.E.LineZeroCut


