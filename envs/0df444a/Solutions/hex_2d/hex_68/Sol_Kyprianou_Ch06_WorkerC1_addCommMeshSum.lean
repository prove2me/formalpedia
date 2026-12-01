-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addCommMeshSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:16:49.074836+00:00
-- url     : https://prove2.me/submissions/ef5a375c-f9eb-44ff-94d0-1759c1ffba71

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a + b = b + a :=
  add_comm a b
