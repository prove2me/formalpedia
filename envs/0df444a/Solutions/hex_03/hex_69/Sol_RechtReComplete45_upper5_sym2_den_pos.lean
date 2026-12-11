-- Prove2me | solution 1 for RechtReComplete45.upper5_sym2_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:02:22.528186+00:00
-- url     : https://prove2.me/submissions/e70f7a37-e5b0-4062-afc3-43c9844f03b0

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open RechtReComplete45

theorem solution (n : Int) (hn : n ≥ 5) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) > 0 := by
  have : (0:Int) < n - 4 := by omega
  have : (0:Int) < n - 3 := by omega
  have : (0:Int) < n - 2 := by omega
  have : (0:Int) < n - 1 := by omega
  have : (0:Int) < n := by omega
  positivity
