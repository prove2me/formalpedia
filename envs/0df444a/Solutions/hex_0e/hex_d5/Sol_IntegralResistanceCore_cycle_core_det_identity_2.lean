-- Prove2me | solution 2 for IntegralResistanceCore.cycle_core_det_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:13:00.544902+00:00
-- url     : https://prove2.me/submissions/38eda304-8332-4e46-a4ca-4c4fa153e557

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (N S : Nat) (hN : 2 ≤ N)
    (hS : 3 * S = N * (N - 1) * (N - 2)) :
    3 * (2 * N * (N - 1) * (N - 1)) = 3 * (4 * S) + 2 * N * (N - 1) * (N + 1) := by
  have h1 : 3 * (4 * S) = 4 * (3 * S) := by omega
  rw [h1, hS]
  have hsub : 3 * (2 * N * (N - 1) * (N - 1)) = (N * (N - 1)) * (6 * (N - 1)) := by
    calc
      3 * (2 * N * (N - 1) * (N - 1))
          = 3 * (2 * (N * (N - 1)) * (N - 1)) := by rw [Nat.mul_assoc 2 N (N - 1)]
      _ = (3 * (2 * (N * (N - 1)))) * (N - 1) := (Nat.mul_assoc 3 _ (N - 1)).symm
      _ = ((3 * 2) * (N * (N - 1))) * (N - 1) := by rw [Nat.mul_assoc 3 2 (N * (N - 1))]
      _ = ((N * (N - 1)) * 6) * (N - 1) := by rw [Nat.mul_comm 6 (N * (N - 1))]
      _ = (N * (N - 1)) * (6 * (N - 1)) := Nat.mul_assoc _ 6 (N - 1)
  have hx : 4 * (N * (N - 1) * (N - 2)) = (N * (N - 1)) * (4 * (N - 2)) := by
    rw [Nat.mul_comm 4, Nat.mul_assoc, Nat.mul_comm (N - 2) 4]
  have hy : 2 * N * (N - 1) * (N + 1) = (N * (N - 1)) * (2 * (N + 1)) := by
    rw [Nat.mul_assoc 2 N (N - 1), Nat.mul_comm 2 (N * (N - 1)), Nat.mul_assoc]
  have hB : 4 * (N - 2) + 2 * (N + 1) = 6 * (N - 1) := by omega
  rw [hsub, hx, hy, ← Nat.mul_add, hB]
