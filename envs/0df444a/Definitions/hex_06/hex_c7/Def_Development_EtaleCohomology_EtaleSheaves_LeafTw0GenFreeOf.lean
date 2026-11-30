-- Prove2me | Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T21:59:51.710808+00:00
-- url     : https://prove2.me/theorems/06c737b8-cb8b-4c78-acb0-9b3554d4979c
-- title:
--   Leaf Tw0 Gen Free Of
-- statement:
--   Definitions and structural lemmas for Leaf Tw0 Gen Free Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0GenFreeOf.lean

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafTw0LocSplitPfM
def LeafTw0TwFree : Prop := ∀ (q : ℕ) [NeZero q] (V : Scheme.{0}) (ζ : Prim q Γ(V, ⊤)),
  twGen 0 ζ = 0 ∨ ∀ c : ULift.{1} (ZMod q), c • twGen 0 ζ = 0 → c = 0
end LateralTheory.E.LeafTw0LocSplitPfM


