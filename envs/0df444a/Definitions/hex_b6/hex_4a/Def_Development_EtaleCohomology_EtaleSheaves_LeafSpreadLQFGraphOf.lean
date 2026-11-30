-- Prove2me | Definitions.hex_b6.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFGraphOf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFGraphOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:24.671152+00:00
-- url     : https://prove2.me/theorems/b64a089f-df07-53f3-99cc-8a497f64f257
-- title:
--   Leaf Spread LQFGraph Of
-- statement:
--   Definitions and structural lemmas for Leaf Spread LQFGraph Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
namespace LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut
abbrev cmp {A B K X : Scheme.{0}} (p : X ⟶ K) (a : A ⟶ B) (b : B ⟶ K) (c : A ⟶ K) (h : a ≫ b = c) :
    pullback c p ⟶ pullback b p :=
  pullback.lift (pullback.fst c p ≫ a) (pullback.snd _ _)
    (by rw [Category.assoc, h]; exact pullback.condition)
end LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut
end


