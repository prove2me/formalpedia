-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.natZeroLeTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:31:10.234692+00:00
-- url     : https://prove2.me/submissions/bba1b119-de0a-441a-97b0-b4c4ba115986

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : 0 ≤ n :=
  Nat.zero_le n
