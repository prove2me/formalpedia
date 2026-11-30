-- Prove2me | solution 1 for N4Code.alpha5_cumulative_eq_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:09.355613+00:00
-- url     : https://prove2.me/submissions/759716c4-ae46-4ea0-b0ec-ed7fe973cb71

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_75.hex_36.Thm_N4Code_alpha5_closed_count1
import Theorems.hex_d6.hex_32.Thm_N4Code_sum_ite_and_eq_lt
import Theorems.hex_e3.hex_f2.Thm_N4Code_sum3_comm

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) =
      ∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d then
              Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by
  let F : ℕ → ℕ → ℕ → ℕ → ℕ := fun i w3 w5 w6 =>
    if Y5WeightCond C w3 w5 w6 ∧ dRow3WeightEq C w3 w5 w6 i then
      Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
        Nat.choose (count C 6) w6
    else 0
  calc
    (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i)
        = ∑ i ∈ Finset.Icc 0 (d - 1),
            ∑ w3 ∈ Finset.Icc 0 (count C 3),
              ∑ w5 ∈ Finset.Icc 0 (count C 5),
                ∑ w6 ∈ Finset.Icc 0 (count C 6), F i w3 w5 w6 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [alpha5_closed_count1 C t i htypes h1 hcol]
    _ = ∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6),
              ∑ i ∈ Finset.Icc 0 (d - 1), F i w3 w5 w6 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w3 hw3
          rw [sum3_comm]
    _ = ∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d then
                Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                  Nat.choose (count C 6) w6
              else 0 := by
          apply Finset.sum_congr rfl; intro w3 hw3
          apply Finset.sum_congr rfl; intro w5 hw5
          apply Finset.sum_congr rfl; intro w6 hw6
          let B : ℕ := Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
            Nat.choose (count C 6) w6
          let X : ℕ := (count C 3 - w3) + (count C 5 - w5) + w6
          have h := sum_ite_and_eq_lt (d := d) (B := B) (P := Y5WeightCond C w3 w5 w6) (X := X) hd
          simpa [F, B, X, dRow3Less, dRow3WeightEq] using h
end N4Code
