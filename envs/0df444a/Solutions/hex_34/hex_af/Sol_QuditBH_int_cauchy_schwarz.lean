-- Prove2me | solution 1 for QuditBH.int_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:03:36.345435+00:00
-- url     : https://prove2.me/submissions/bdbf1403-b9db-4138-94e9-24782b9233d7

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_33.hex_7c.Thm_QuditBH_sumDiffSq_eq
import Theorems.hex_ec.hex_4e.Thm_QuditBH_sumDiffSq_nonneg

open QuditBH

theorem solution : ∀ (xs : List Int),
    (listSum xs) * (listSum xs) <= (xs.length : Int) * listSumSq xs
  | [] => by simp [listSum, listSumSq]
  | x :: xs => by
    have ih := solution xs
    have hnn := sumDiffSq_nonneg x xs
    have heq := sumDiffSq_eq x xs
    have hcross : 2 * (x * listSum xs) <= (xs.length : Int) * (x * x) + listSumSq xs := by
      omega
    simp only [listSum, listSumSq, List.length_cons]
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcast]
    have hlhs : (x + listSum xs) * (x + listSum xs) =
        x * x + 2 * (x * listSum xs) + listSum xs * listSum xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (listSum xs) x]
      omega
    have hrhs : ((xs.length : Int) + 1) * (x * x + listSumSq xs) =
        (xs.length : Int) * (x * x) + (xs.length : Int) * listSumSq xs + x * x + listSumSq xs := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hlhs, hrhs]
    omega
