-- Prove2me | Definitions.hex_55.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCokIsoPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafCokIsoPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:21.690161+00:00
-- url     : https://prove2.me/theorems/5562e0f4-b52a-5590-8db1-7d5bb72d118e
-- title:
--   Leaf Cok Iso Pf
-- statement:
--   Definitions and structural lemmas for Leaf Cok Iso Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCokIsoPf.lean

import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
def LeafFreePb : Prop := ∀ (R : Type) [CommRing R] {A' A B' B : PSh} (t : A' ⟶ B') (l : A' ⟶ A) (r : B' ⟶ B)
  (b : A ⟶ B), IsPullback t l r b → Mono r → Mono b →
  IsPullback ((free R).map t) ((free R).map l) ((free R).map r) ((free R).map b)
end LateralTheory.CohomologicalPurity.Thom.ExcSp


