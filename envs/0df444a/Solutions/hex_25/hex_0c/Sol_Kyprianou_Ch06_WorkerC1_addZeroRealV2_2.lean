-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.addZeroRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:15.257345+00:00
-- url     : https://prove2.me/submissions/c75af583-3711-4cd6-a818-4a14eda3dc04

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a + 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
