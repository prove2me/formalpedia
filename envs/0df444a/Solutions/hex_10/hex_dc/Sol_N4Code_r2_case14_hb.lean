-- Prove2me | solution 1 for N4Code.r2_case14_hb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:36.706893+00:00
-- url     : https://prove2.me/submissions/d6340ae7-6c96-4273-8655-4b3f2bbb30ba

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
theorem _root_.solution {a b c : ℕ} (hcb : c ≤ b) (hpar4 : SameParity a b (c + 1)) :
    c + 1 ≤ b := by
  have hb1c : Even b ↔ Even (c + 1) := hpar4.2
  have hparbc : ¬ (Even b ↔ Even c) := by
    have h' : Even b ↔ ¬ Even c := by
      rw [Nat.even_add_one] at hb1c
      exact hb1c
    tauto
  by_contra hb
  have : b = c := by omega
  exact hparbc (by rw [this])
end N4Code
