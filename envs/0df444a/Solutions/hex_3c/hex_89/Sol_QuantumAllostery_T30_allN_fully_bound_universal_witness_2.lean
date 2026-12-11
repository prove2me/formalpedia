-- Prove2me | solution 2 for QuantumAllostery.T30_allN_fully_bound_universal_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:20:25.557834+00:00
-- url     : https://prove2.me/submissions/04bd989a-eaef-4bbd-8853-af7597fa746c

import Theorems.hex_50.hex_8a.Thm_QuantumAllostery_mul_pos_int

open QuantumAllostery

theorem solution (K N : Int) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    -- With b = 1/(4*N^2 + 1), N^2 * b < 1/4 <= K/4:
    4 * (N * N) < K * (4 * (N * N) + 1) := by
  have hN2 : 1 ≤ N * N := mul_pos_int hN hN
  have h1 : 4 * (N * N) + 1 ≤ K * (4 * (N * N) + 1) := by
    have := Int.mul_le_mul_of_nonneg_right hK (by omega : 0 ≤ 4 * (N * N) + 1)
    omega
  omega
