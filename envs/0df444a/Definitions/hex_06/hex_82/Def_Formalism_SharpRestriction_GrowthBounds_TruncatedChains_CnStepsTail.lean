-- Prove2me | Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:44:07.584001+00:00
-- url     : https://prove2.me/theorems/0682c151-0295-54ec-9559-a872d98cafdb
-- title:
--   Cn Steps Tail
-- statement:
--   Definitions and structural lemmas for Cn Steps Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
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
abbrev Steps (n : ℕ) := Relation.ReflTransGen (Step n)
end Formalism.MainNotions.G.ExtremalProjector


