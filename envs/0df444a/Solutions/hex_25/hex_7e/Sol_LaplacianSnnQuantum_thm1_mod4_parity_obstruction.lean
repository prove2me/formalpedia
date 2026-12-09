-- Prove2me | solution 1 for LaplacianSnnQuantum.thm1_mod4_parity_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:30:14.462526+00:00
-- url     : https://prove2.me/submissions/7e891c27-6c47-4dbc-b0ab-b5ab135b1434

import Definitions.hex_e7.hex_13.Def_LaplacianSnnQuantumCore_84C8Y9

open LaplacianSnnQuantum LaplacianSnnQuantum.ZEis

theorem solution (k : Int) :
    (((4 * k + 2) * (4 * k + 1)) / 2) % 2 = 1 ∧
    (((4 * k + 3) * (4 * k + 2)) / 2) % 2 = 1 := by
  constructor
  · have h1 : (4 * k + 2) * (4 * k + 1) = 2 * (8 * (k * k) + 6 * k + 1) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]
      have c1 : (4 * k) * (4 * k) = 16 * (k * k) := by
        rw [Int.mul_assoc, Int.mul_comm k (4 * k), Int.mul_assoc, ← Int.mul_assoc 4 4]; rfl
      omega
    rw [h1, Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ≠ 0)]
    omega
  · have h2 : (4 * k + 3) * (4 * k + 2) = 2 * (8 * (k * k) + 10 * k + 3) := by
      simp only [Int.add_mul, Int.mul_add]
      have c1 : (4 * k) * (4 * k) = 16 * (k * k) := by
        rw [Int.mul_assoc, Int.mul_comm k (4 * k), Int.mul_assoc, ← Int.mul_assoc 4 4]; rfl
      omega
    rw [h2, Int.mul_ediv_cancel_left _ (by decide : (2 : Int) ≠ 0)]
    omega
