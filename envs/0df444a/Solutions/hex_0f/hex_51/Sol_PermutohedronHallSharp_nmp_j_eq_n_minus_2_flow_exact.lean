-- Prove2me | solution 1 for PermutohedronHallSharp.nmp_j_eq_n_minus_2_flow_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:32:36.741032+00:00
-- url     : https://prove2.me/submissions/9020278b-427d-4903-9200-bf00e924051a

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution (n : Int) (hn : n ≥ 4) :
    (2 * (n - 1) - 1 > 0) ∧
    (3 * (n - 1) - 1 > 0) ∧
    ((3 * n - 7) * (n - 1) - (n - 3) = (n - 2) * (3 * n - 5)) ∧
    ((3 * n - 8) * (n - 1) + 2 = (n - 2) * (3 * n - 5)) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have h1 : (3 * n - 7) * (n - 1) = 3 * (n * n) - 10 * n + 7 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, Int.mul_assoc]; omega
    have h2 : (n - 2) * (3 * n - 5) = 3 * (n * n) - 11 * n + 10 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n (3 * n), Int.mul_assoc]; omega
    omega
  · have h1 : (3 * n - 8) * (n - 1) = 3 * (n * n) - 11 * n + 8 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, Int.mul_assoc]; omega
    have h2 : (n - 2) * (3 * n - 5) = 3 * (n * n) - 11 * n + 10 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n (3 * n), Int.mul_assoc]; omega
    omega
