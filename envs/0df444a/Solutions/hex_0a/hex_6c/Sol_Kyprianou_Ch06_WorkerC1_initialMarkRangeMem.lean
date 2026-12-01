-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.initialMarkRangeMem
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:22:45.06129+00:00
-- url     : https://prove2.me/submissions/ae041071-5e2d-4bb9-ae18-733370532829

import Mathlib

theorem solution
    (n : Nat) : 0 ∈ Finset.range (n + 1) := by
  simp
