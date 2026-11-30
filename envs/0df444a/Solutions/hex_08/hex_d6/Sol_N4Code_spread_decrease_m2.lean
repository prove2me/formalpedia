-- Prove2me | solution 1 for N4Code.spread_decrease_m2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:28.865551+00:00
-- url     : https://prove2.me/submissions/c7554936-4759-43c4-a1a6-bc3cb6ef008a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {a b c : ℕ} (h1 : c ≤ b) (h2 : b ≤ a) (hsp : 3 ≤ a - c) :
    max (a - 2) (max b (c + 2)) - min (a - 2) (min b (c + 2)) < a - c := by
  by_cases hba : b < a
  · have hM : max (a - 2) (max b (c + 2)) ≤ a - 1 := by
      rw [Nat.max_le]; constructor
      · omega
      · rw [Nat.max_le]; constructor <;> omega
    have hm : c ≤ min (a - 2) (min b (c + 2)) := by
      rw [Nat.le_min]; constructor
      · omega
      · rw [Nat.le_min]; constructor <;> omega
    omega
  · have hab : a = b := by omega
    have hM : max (a - 2) (max b (c + 2)) ≤ a := by
      rw [Nat.max_le]; constructor
      · omega
      · rw [Nat.max_le]; constructor <;> omega
    have hm : c + 1 ≤ min (a - 2) (min b (c + 2)) := by
      rw [Nat.le_min]; constructor
      · omega
      · rw [Nat.le_min]; constructor <;> omega
    omega
end N4Code
