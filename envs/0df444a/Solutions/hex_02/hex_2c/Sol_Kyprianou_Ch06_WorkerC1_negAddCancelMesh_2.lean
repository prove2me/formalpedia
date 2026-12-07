-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.negAddCancelMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:17.059652+00:00
-- url     : https://prove2.me/submissions/53c81f5f-1f0f-4c6b-9f2c-bd4c7beafd7b

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : -a + a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
