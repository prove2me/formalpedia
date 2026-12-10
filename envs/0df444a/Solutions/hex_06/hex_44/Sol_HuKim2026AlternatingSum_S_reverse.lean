-- Prove2me | solution 1 for HuKim2026AlternatingSum.S_reverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:12:17.943513+00:00
-- url     : https://prove2.me/submissions/7e751897-6070-403a-b538-c1296210cf79

import Mathlib
import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
open Polynomial HuKim2026AlternatingSum

theorem solution (f : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) :
    S m f = (-1) ^ (m - 1) * S m (f.comp (C ((m : ℚ) - 1) - X)) := by
  unfold S
  rw [← Finset.sum_range_reflect (fun k => (-1 : ℚ) ^ k * f.eval (k : ℚ)) m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < m := Finset.mem_range.mp hj
  have hc : ((m - 1 - j : ℕ) : ℚ) = (m : ℚ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hm]; simp
  simp only [eval_comp, eval_sub, eval_C, eval_X, hc]
  have : (-1 : ℚ) ^ (m - 1 - j) * (-1) ^ j = (-1) ^ (m-1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (-1 : ℚ) ^ (m - 1 - j) = (-1) ^ (m-1) * (-1) ^ j := by
    calc (-1:ℚ) ^ (m - 1 - j) = (-1) ^ (m - 1 - j) * ((-1) ^ j * (-1) ^ j) := by rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = _ := by rw [← mul_assoc, this]
  rw [h2]; ring
