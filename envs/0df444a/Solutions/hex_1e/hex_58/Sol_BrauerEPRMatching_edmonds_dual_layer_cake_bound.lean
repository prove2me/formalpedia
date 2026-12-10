-- Prove2me | solution 1 for BrauerEPRMatching.edmonds_dual_layer_cake_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:49:47.213266+00:00
-- url     : https://prove2.me/submissions/785bd632-f13e-4607-95dc-cc154e0ed309

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (d W_star W_odd y_sum z_odd_sum : Int) :
    (W_star + (d - 1) * y_sum) + (W_odd + (d - 1) * z_odd_sum)
      = (W_star + W_odd) + (d - 1) * (y_sum + z_odd_sum) := by ring
