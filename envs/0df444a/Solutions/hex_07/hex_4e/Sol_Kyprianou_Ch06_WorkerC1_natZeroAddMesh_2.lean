-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.natZeroAddMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:13.31449+00:00
-- url     : https://prove2.me/submissions/c6ec622f-34ae-45c9-9131-083eb7e1f63a

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : 0 + n = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
