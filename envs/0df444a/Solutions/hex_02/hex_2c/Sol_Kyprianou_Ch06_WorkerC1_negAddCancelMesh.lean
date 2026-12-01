-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.negAddCancelMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:26:37.31523+00:00
-- url     : https://prove2.me/submissions/49e4d90c-7965-4470-99e7-18accf906cf4

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : -a + a = 0 :=
  neg_add_cancel a
