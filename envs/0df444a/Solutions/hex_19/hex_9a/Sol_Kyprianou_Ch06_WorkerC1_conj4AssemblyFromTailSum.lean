-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.conj4AssemblyFromTailSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:16:44.92117+00:00
-- url     : https://prove2.me/submissions/60de77d9-8e57-4e36-bff1-c5b86a9cf1e2

import Mathlib
set_option autoImplicit false
theorem solution (a b c d e : Real)
    (h : a ≤ b + c + d) (ht : c + d ≤ e) :
    a ≤ b + e := by
  linarith
