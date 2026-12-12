-- Prove2me | solution 2 for QuditBH.sumDiffSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:03:24.930039+00:00
-- url     : https://prove2.me/submissions/55a15c32-0924-43a9-9eb2-ca4673b7b8d6

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (x : Int) : ∀ (xs : List Int),
    sumDiffSq x xs = (xs.length : Int) * (x * x) - 2 * (x * listSum xs) + listSumSq xs
  | [] => by simp [sumDiffSq, listSum, listSumSq]
  | y :: ys => by
    have ih := solution x ys
    simp only [sumDiffSq, listSum, listSumSq, List.length_cons]
    rw [ih]
    have hexp : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
      omega
    have hmul1 : ((ys.length : Int) + 1) * (x * x) = (ys.length : Int) * (x * x) + x * x := by
      rw [Int.add_mul, Int.one_mul]
    have hmul2 : x * (y + listSum ys) = x * y + x * listSum ys := Int.mul_add x y (listSum ys)
    have hcast : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
    rw [hcast, hmul1, hmul2, hexp]
    omega
