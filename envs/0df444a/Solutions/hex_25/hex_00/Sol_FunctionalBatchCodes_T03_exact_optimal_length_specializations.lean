-- Prove2me | solution 1 for FunctionalBatchCodes.T03_exact_optimal_length_specializations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:14:59.342553+00:00
-- url     : https://prove2.me/submissions/3ba30d5b-caa0-4f7b-8825-9dea5387ac35

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (n N : Nat)
    (h : 2 * (N + 1) * N ≤ n * (N + 1)) :
    2 * N ≤ n := by
  have hcomm : 2 * (N + 1) * N = (2 * N) * (N + 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (N + 1) N, ← Nat.mul_assoc]
  rw [hcomm] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos N)
