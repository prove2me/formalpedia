-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.bd_eight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:34:07.25598+00:00
-- url     : https://prove2.me/submissions/712ad788-e02b-45c6-aa0f-9e4b776230d8

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Finset
namespace UpperTheory.Zero.LLC.CharacterSumPairs
private theorem pf8 : Nat.primeFactors 8 = {2} := by norm_num [Nat.primeFactors, Nat.primeFactorsList]
end UpperTheory.Zero.LLC.CharacterSumPairs
end

set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (g : ℕ) : bd g 8 = g ^ 4 - 1 := by simp [bd, pf8]
end UpperTheory.Zero.LLC.CharacterSumPairs
