-- Prove2me | Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- name    : Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:40:33.903066+00:00
-- url     : https://prove2.me/theorems/bb5459cd-be3a-5c55-ac83-c5a8be688d3b
-- title:
--   Pin Num
-- statement:
--   Definitions and structural lemmas for Pin Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
namespace UpperTheory.Zero.LLC.CharacterSumPairs
def bd (g n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, (g ^ (n / p) - 1)
end UpperTheory.Zero.LLC.CharacterSumPairs


