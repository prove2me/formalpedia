-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.natZeroLeTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:25:31.116179+00:00
-- url     : https://prove2.me/submissions/d334ced5-db1d-4917-b612-68aa13b8d89a

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : 0 ≤ n := by 
  first | exact le_rfl | exact bot_le | exact le_top
