-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.geomSumEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:58:19.925074+00:00
-- url     : https://prove2.me/submissions/c8291386-cc8e-4311-aab2-bda9e43cb9c9

import Mathlib
set_option autoImplicit false
theorem solution
    (q : Real) (n : Nat) : (1 - q) * ∑ i ∈ Finset.range n, q ^ i = 1 - q ^ n := by
  have h := geom_sum_mul q n
  have h2 : (1 - q) * ∑ i ∈ Finset.range n, q ^ i = -((∑ i ∈ Finset.range n, q ^ i) * (q - 1)) := by ring
  rw [h2, h]
  ring
