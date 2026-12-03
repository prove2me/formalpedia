-- Prove2me | Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:48.91484+00:00
-- url     : https://prove2.me/theorems/95a22a06-d652-5184-8985-5fcd814b9716
-- title:
--   Leaf Exc Of Eqv Pf Sq
-- statement:
--   Definitions and structural lemmas for Leaf Exc Of Eqv Pf Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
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
namespace LateralTheory.CohomologicalPurity.TubeCut
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
end LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
def LeafChiSq : Prop := ∀ {P' P : Arrow Spc} (φ : P' ⟶ P),
  IsPushout (dbl.inr P') (chi φ).right (dbl.map (chi φ)) (dbl.inr (QQ φ))
def LeafCokPush : Prop := ∀ (q : ℕ) {A B C D : Cx (ZMod q)} (f : A ⟶ B) (g : A ⟶ C) (a : B ⟶ D) (b : C ⟶ D)
  (h : IsPushout f g a b), IsIso (cokernel.map f b g a h.w)
end LateralTheory.CohomologicalPurity.TubeCut


