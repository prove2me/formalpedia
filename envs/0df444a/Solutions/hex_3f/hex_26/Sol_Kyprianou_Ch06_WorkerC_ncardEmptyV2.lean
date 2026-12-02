-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ncardEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:05:23.563303+00:00
-- url     : https://prove2.me/submissions/9fb422db-4dfd-4085-b7fc-054239b88091

import Mathlib
set_option autoImplicit false
theorem solution : Set.ncard (∅ : Set Nat) = 0 := by
  simp
