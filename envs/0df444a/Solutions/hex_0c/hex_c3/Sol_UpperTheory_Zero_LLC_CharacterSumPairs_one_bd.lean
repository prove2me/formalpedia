-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.one_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:38:31.261585+00:00
-- url     : https://prove2.me/submissions/fd587f6d-d668-43f7-b20e-d14eb9689962

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
import Theorems.hex_f0.hex_99.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_two
import Theorems.hex_1b.hex_92.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_four
import Theorems.hex_13.hex_8c.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_six
import Theorems.hex_33.hex_1c.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_two_bd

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
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (g n : ℕ) (hg : 2 ≤ g) (hn : 0 < n) : n * bd g n + 1 < g ^ n := by
  by_cases hex : (g = 2 ∧ n = 2) ∨ (g = 3 ∧ n = 2) ∨ (g = 2 ∧ n = 4) ∨ (g = 2 ∧ n = 6)
  · rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [bd_two]
      norm_num
    · rw [bd_two]
      norm_num
    · rw [bd_four]
      norm_num
    · rw [bd_six]
      norm_num
  · have h2 := two_bd g n hg hn hex
    linarith [Nat.mul_le_mul_right (bd g n) (show n ≤ 2 * n by omega)]
end UpperTheory.Zero.LLC.CharacterSumPairs
