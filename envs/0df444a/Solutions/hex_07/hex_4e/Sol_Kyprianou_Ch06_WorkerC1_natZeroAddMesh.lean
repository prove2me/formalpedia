-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.natZeroAddMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:30:59.197987+00:00
-- url     : https://prove2.me/submissions/d556a288-da8c-441e-8692-34aca66b7b29

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : 0 + n = n :=
  Nat.zero_add n
