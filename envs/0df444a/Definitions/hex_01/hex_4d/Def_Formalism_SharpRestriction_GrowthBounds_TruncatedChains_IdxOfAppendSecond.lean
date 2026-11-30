-- Prove2me | Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:23.976245+00:00
-- url     : https://prove2.me/theorems/014d7925-e96e-5916-869a-237ab02b80f6
-- title:
--   Idx Of Append Second
-- statement:
--   Definitions and structural lemmas for Idx Of Append Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean

import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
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
section Pos
variable {α : Type*} [BEq α] [LawfulBEq α]
end Pos
variable {n : ℕ}
def meas (j : ℕ) (l : List (Fin n × Fin n)) : ℕ := ∑ r : Fin n × Fin n, if r.1.val = j then l.idxOf r else 0
end Formalism.MainNotions.G.ExtremalProjector


