-- Prove2me | solution 1 for N4Code.linear_count_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:05.80986+00:00
-- url     : https://prove2.me/submissions/2e7989a1-c29c-4408-a74f-c9e713efcf76

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_a1.hex_2e.Thm_N4Code_linear_fiber_3
import Theorems.hex_d5.hex_ab.Thm_N4Code_card_fin_lt
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} : count (linearCode n3 n5 n6) 3 = n3 := by
  rw [count_eq_card]
  change (fiber (linearCode n3 n5 n6) 3).card = n3
  rw [linear_fiber_3]
  exact card_fin_lt (m := n3) (n := n3 + n5 + n6) (by omega)
end N4Code
