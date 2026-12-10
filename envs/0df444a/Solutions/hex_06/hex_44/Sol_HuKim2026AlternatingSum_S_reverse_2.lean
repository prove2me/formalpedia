-- Prove2me | solution 2 for HuKim2026AlternatingSum.S_reverse
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:12:29.318916+00:00
-- url     : https://prove2.me/submissions/be3bca8f-95c4-4cb3-adbb-3f0004f51541

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib
open HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem solution (f : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) :
    S m f = (-1) ^ (m - 1) * S m (f.comp (C ((m : ℚ) - 1) - X)) := by
  unfold S
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [eval_comp, eval_sub, eval_C, eval_X]
  have e1 : ((m - 1 - j : ℕ) : ℚ) = (m : ℚ) - 1 - (j : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have e2 : (m : ℚ) - 1 - ((m : ℚ) - 1 - (j : ℚ)) = (j : ℚ) := by ring
  rw [e1]
  have e3 : (-1 : ℚ) ^ (m - 1) = (-1) ^ (m - 1 - j) * (-1) ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [e3]
  have : ((-1 : ℚ) ^ j) * (-1) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-((-1 : ℚ) ^ (m - 1 - j) * eval ((m : ℚ) - 1 - (j : ℚ)) f)) * this


