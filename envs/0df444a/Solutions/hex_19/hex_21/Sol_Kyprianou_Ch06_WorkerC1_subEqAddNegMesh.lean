-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.subEqAddNegMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:24:31.122215+00:00
-- url     : https://prove2.me/submissions/03942cbb-b923-4966-9d6e-c7013f78a231

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a - b = a + -b :=
  sub_eq_add_neg a b
