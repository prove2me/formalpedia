-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.sun_fund_all_N_sector_C_trivial_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:12:14.672189+00:00
-- url     : https://prove2.me/submissions/241d3e6d-5b9d-44d1-a8cf-1e3e0d91b1fb

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30
import Theorems.hex_89.hex_36.Thm_LieLindbladMilnorSpinParity_sq_nonneg

open LieLindbladMilnorSpinParity

theorem solution (N x y : Int) (hN : 2 ≤ N) :
    let q1_11 := N * N * (N - 1)
    let q1_12 := N * (N - 1) * (N - 1)
    let q1_22 := (N - 1) * (N - 1) * (N - 1)
    let q2_11 := N * N * (N - 1) * (N + 2)
    let q2_12 := N * N * (N - 1) * (N - 1)
    let q2_22 := (N - 1) * (N - 1) * (N * N - 2 * N + 2)
    let k_num := N * N - 2 * N + 4
    let m11 := N * q2_11 - k_num * q1_11
    let m12 := N * q2_12 - k_num * q1_12
    let m22 := N * q2_22 - k_num * q1_22
    let zx := -(N - 2)
    let zy := 2 * N
    (m11 * x * x + 2 * m12 * x * y + m22 * y * y =
      (2 * N * (N - 1) * x + (N - 1) * (N - 2) * y) *
      (2 * N * (N - 1) * x + (N - 1) * (N - 2) * y)) ∧
    (0 ≤ m11 * x * x + 2 * m12 * x * y + m22 * y * y) ∧
    (q1_11 * zx * zx + 2 * q1_12 * zx * zy + q1_22 * zy * zy = N * N * N * N * (N - 1)) ∧
    (0 < N * N * N * N * (N - 1)) := by
  have hsq := sq_nonneg (2 * N * (N - 1) * x + (N - 1) * (N - 2) * y)
  have hN2 : 0 < N * N := Int.mul_pos (by omega) (by omega)
  have hN4 : 0 < (N * N) * (N * N) := Int.mul_pos hN2 hN2
  have hN4m1 : 0 < ((N * N) * (N * N)) * (N - 1) := Int.mul_pos hN4 (by omega)
  refine ⟨by grind, ?_, by grind, ?_⟩
  · have hform :
      (N * (N * N * (N - 1) * (N + 2)) - (N * N - 2 * N + 4) * (N * N * (N - 1))) * x * x +
      2 * (N * (N * N * (N - 1) * (N - 1)) - (N * N - 2 * N + 4) * (N * (N - 1) * (N - 1))) * x * y +
      (N * ((N - 1) * (N - 1) * (N * N - 2 * N + 2)) - (N * N - 2 * N + 4) * ((N - 1) * (N - 1) * (N - 1))) * y * y =
      (2 * N * (N - 1) * x + (N - 1) * (N - 2) * y) *
      (2 * N * (N - 1) * x + (N - 1) * (N - 2) * y) := by grind
    omega
  · have heq : N * N * N * N * (N - 1) = ((N * N) * (N * N)) * (N - 1) := by grind
    omega
