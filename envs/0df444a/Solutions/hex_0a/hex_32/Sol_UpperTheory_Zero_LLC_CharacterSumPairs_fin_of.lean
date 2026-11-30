-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.fin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:08.991821+00:00
-- url     : https://prove2.me/submissions/828acf07-6550-4a9f-a326-174386d97df5

import Mathlib
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
import Definitions.hex_38.hex_78.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinFld

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (hn : 0 < n) (hr : Module.finrank (ZMod g) K = n) : Finite K := by
  haveI : Module.Finite (ZMod g) K := Module.finite_of_finrank_pos (by rw [hr]; exact hn)
  exact Module.finite_of_finite (ZMod g)
end UpperTheory.Zero.LLC.CharacterSumPairs
