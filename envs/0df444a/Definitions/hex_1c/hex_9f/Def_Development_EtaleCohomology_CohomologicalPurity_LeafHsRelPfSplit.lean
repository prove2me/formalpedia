-- Prove2me | Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:16.71187+00:00
-- url     : https://prove2.me/theorems/1c9f809a-c4aa-548c-9fa3-31ece11301b4
-- title:
--   Leaf Hs Rel Pf Split
-- statement:
--   Definitions and structural lemmas for Leaf Hs Rel Pf Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean

import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Pretriangulated
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
def LeafDblCok : Prop := ∀ (R : Type) [CommRing R] (P : Arrow Spc), Mono P.hom → ∀ n : ℤ,
  IsIso (cokernel.map _ _ _ _ (sqw (dbl_sq R P) n))
end LateralTheory.CohomologicalPurity.Thom.ExcSp


