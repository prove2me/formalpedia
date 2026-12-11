-- Prove2me | solution 1 for QuantumKExtendibility.cs_cross_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:29:06.84499+00:00
-- url     : https://prove2.me/submissions/7f363ea0-2ce0-4b51-acf8-b7e83903a3cc

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_23.hex_26.Thm_QuantumKExtendibility_listSumSq_cons
import Theorems.hex_c9.hex_e1.Thm_QuantumKExtendibility_listSum_cons
import Theorems.hex_a4.hex_a8.Thm_QuantumKExtendibility_two_ab_le_sq_sum

open QuantumKExtendibility

theorem solution (a : Int) :
    ∀ xs : List Int, 2 * a * listSum xs ≤ (xs.length : Int) * (a * a) + listSumSq xs := by
  intro xs
  induction xs with
  | nil =>
    unfold listSum listSumSq
    simp
  | cons x rest ih =>
    rw [listSum_cons, listSumSq_cons, List.length_cons]
    have hpair := two_ab_le_sq_sum a x
    have hmul : 2 * a * (x + listSum rest) = 2 * a * x + 2 * a * listSum rest :=
      Int.mul_add (2 * a) x (listSum rest)
    have hlen : ((rest.length + 1 : Nat) : Int) * (a * a) = (rest.length : Int) * (a * a) + a * a := by
      have : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    rw [hmul, hlen]
    omega
