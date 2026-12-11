-- Prove2me | solution 1 for HodgeBraessCore.surgery_sandwich_factor_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:56:35.405838+00:00
-- url     : https://prove2.me/submissions/3fefbbf9-c26c-4169-a335-7210bf56a67e

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (x y : Int) (hx : 0 < x) (hy : 0 < y) :
    let m := if x ≤ y then x else y
    m * (x + y) ≤ 2 * (x * y) ∧ x * y ≤ m * (x + y) := by
  dsimp only
  split
  · rename_i hxy
    constructor
    · rw [Int.mul_add]
      have h1 : x * x ≤ x * y := Int.mul_le_mul_of_nonneg_left hxy (by omega)
      omega
    · rw [Int.mul_add]
      have h2 : 0 ≤ x * x := Int.mul_nonneg (by omega) (by omega)
      omega
  · rename_i hnot
    have hyx : y ≤ x := by omega
    constructor
    · rw [Int.mul_add, Int.mul_comm y x]
      have h1 : y * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hyx (by omega)
      omega
    · rw [Int.mul_add, Int.mul_comm y x]
      have h2 : 0 ≤ y * y := Int.mul_nonneg (by omega) (by omega)
      omega
