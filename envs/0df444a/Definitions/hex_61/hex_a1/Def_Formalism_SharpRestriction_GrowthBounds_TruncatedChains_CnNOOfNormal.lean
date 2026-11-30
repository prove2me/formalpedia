-- Prove2me | Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:00.66794+00:00
-- url     : https://prove2.me/theorems/61a1f644-a5b3-52bc-a40f-329a5663f72d
-- title:
--   Cn NOOf Normal
-- statement:
--   Definitions and structural lemmas for Cn NOOf Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNOOfNormal.lean

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
def NO (n j : ℕ) (l : List (Fin n × Fin n)) : Prop :=
  l.Nodup ∧ (∀ ab ∈ l, j ≤ ab.1.val ∧ ab.1.val < ab.2.val) ∧
    (∀ a b : Fin n, j ≤ a.val → a.val < b.val → (a, b) ∈ l) ∧
    ∀ a b c : Fin n, j ≤ a.val → a.val < b.val → b.val < c.val →
      (l.idxOf (a, b) < l.idxOf (a, c) ∧ l.idxOf (a, c) < l.idxOf (b, c)) ∨
      (l.idxOf (b, c) < l.idxOf (a, c) ∧ l.idxOf (a, c) < l.idxOf (a, b))
end Formalism.MainNotions.G.ExtremalProjector


