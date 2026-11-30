-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.unit_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:49:08.085511+00:00
-- url     : https://prove2.me/submissions/c094802f-2d46-4b69-a285-6ee151f3c1dd

import Mathlib
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
import Definitions.hex_38.hex_78.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinFld
import Theorems.hex_0a.hex_32.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_fin_of
import Theorems.hex_bc.hex_53.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_natCard_K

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
theorem _root_.solution (hn : 0 < n) (hr : Module.finrank (ZMod g) K = n) (z : Kˣ) : z ^ g ^ n = z := by
  haveI := fin_of hn hr
  letI := Fintype.ofFinite K
  have hc : Fintype.card K = g ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_K hn hr
  ext
  push_cast
  rw [← hc, FiniteField.pow_card]
end UpperTheory.Zero.LLC.CharacterSumPairs
