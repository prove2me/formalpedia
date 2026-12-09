-- Prove2me | solution 1 for SignedHermitianBN.cubic_trace_k1_sharp_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:36:32.296645+00:00
-- url     : https://prove2.me/submissions/0f610316-3e83-4710-b3df-d9357162a862

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98
import Theorems.hex_1d.hex_20.Thm_SignedHermitianBN_sq_nonneg_int

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (x N : Int) (hx : 0 ≤ x) (hN : 0 ≤ N)
    (hcub : (x * x) * (x * x) * (x * x) ≤ N * N * N) :
    2 * (x * x) ≤ x * x + N := by
  have _hx := hx
  by_cases hle : x * x ≤ N
  · omega
  · have hgt : N < x * x := by omega
    have h1 : N * N ≤ N * (x * x) := Int.mul_le_mul_of_nonneg_left (by omega) hN
    have h2 : N * (x * x) < (x * x) * (x * x) := Int.mul_lt_mul_of_pos_right hgt (by
      have hsq : 0 ≤ x * x := sq_nonneg_int x
      omega)
    have hsq_lt : N * N < (x * x) * (x * x) := by omega
    have h3 : N * N * N ≤ N * N * (x * x) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg hN hN)
    have h4 : N * N * (x * x) < (x * x) * (x * x) * (x * x) :=
      Int.mul_lt_mul_of_pos_right hsq_lt (by
        have hsq : 0 ≤ x * x := sq_nonneg_int x
        omega)
    omega
