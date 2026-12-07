-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.subEqAddNegMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:27.145619+00:00
-- url     : https://prove2.me/submissions/88a3d41c-dcbd-4538-b43b-c93978315327

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a - b = a + -b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
