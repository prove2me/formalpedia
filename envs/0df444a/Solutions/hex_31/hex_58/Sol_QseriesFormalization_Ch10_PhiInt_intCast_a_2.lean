-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.intCast_a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:56:17.130291+00:00
-- url     : https://prove2.me/submissions/cafdf0ac-d638-4eb4-9657-69f90df83c51

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 120000
theorem solution (n : Int) : ((n : PhiInt).a) = n := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
