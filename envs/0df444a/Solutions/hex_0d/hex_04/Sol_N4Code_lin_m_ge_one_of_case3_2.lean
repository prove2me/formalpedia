-- Prove2me | solution 2 for N4Code.lin_m_ge_one_of_case3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:19.357164+00:00
-- url     : https://prove2.me/submissions/d51620a4-686a-4c1c-b0da-3e1201f95454

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
theorem solution {n3 n5 n6 m : ℕ} (hgt : n5 + 1 < n3)
    (hm : n3 + n6 = 2 * m + 1) : 1 ≤ m := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
