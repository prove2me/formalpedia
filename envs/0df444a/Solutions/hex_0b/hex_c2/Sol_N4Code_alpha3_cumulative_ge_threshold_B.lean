-- Prove2me | solution 1 for N4Code.alpha3_cumulative_ge_threshold_B
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:32.260207+00:00
-- url     : https://prove2.me/submissions/5bd75961-e2fa-4f57-a388-a3ad37551905

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_49.hex_38.Thm_N4Code_alpha3_closed_count1
import Theorems.hex_e5.hex_69.Thm_N4Code_sum_ite_and_eq_le
import Theorems.hex_e3.hex_f2.Thm_N4Code_sum3_comm

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥
      ∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d then
              Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by
  let B : ℕ → ℕ → ℕ → ℕ := fun w3 w5 w6 =>
    Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 * Nat.choose (count C 6) w6
  have hpoint : ∀ i : ℕ,
      alpha3 C t i ≥
        ∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if Y3WeightCondB C w3 w5 w6 ∧ dRow2WeightEq C w3 w5 w6 i then B w3 w5 w6
              else 0 := by
    intro i
    rw [alpha3_closed_count1 C t i htypes h1 hcol]
    apply Finset.sum_le_sum; intro w3 hw3
    apply Finset.sum_le_sum; intro w5 hw5
    apply Finset.sum_le_sum; intro w6 hw6
    by_cases hB : Y3WeightCondB C w3 w5 w6 ∧ dRow2WeightEq C w3 w5 w6 i
    · rw [if_pos hB]
      rw [if_pos (show (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
          dRow2WeightEq C w3 w5 w6 i from ⟨Or.inr hB.1, hB.2⟩)]
    · rw [if_neg hB]
      exact Nat.zero_le _
  calc
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥
        ∑ i ∈ Finset.Icc 1 d,
          ∑ w3 ∈ Finset.Icc 0 (count C 3),
            ∑ w5 ∈ Finset.Icc 0 (count C 5),
              ∑ w6 ∈ Finset.Icc 0 (count C 6),
                if Y3WeightCondB C w3 w5 w6 ∧ dRow2WeightEq C w3 w5 w6 i then B w3 w5 w6
                else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpoint i
    _ = ∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6),
              ∑ i ∈ Finset.Icc 1 d,
                if Y3WeightCondB C w3 w5 w6 ∧ dRow2WeightEq C w3 w5 w6 i then B w3 w5 w6
                else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w3 hw3
      rw [sum3_comm]
    _ = ∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d then B w3 w5 w6
              else 0 := by
      apply Finset.sum_congr rfl; intro w3 hw3
      apply Finset.sum_congr rfl; intro w5 hw5
      apply Finset.sum_congr rfl; intro w6 hw6
      let X : ℕ := 1 + (count C 3 - w3) + w5 + (count C 6 - w6)
      have hX : 1 ≤ X := by omega
      have h := sum_ite_and_eq_le (d := d) (B := B w3 w5 w6)
        (P := Y3WeightCondB C w3 w5 w6) (X := X) hX
      simpa [X, dRow2Le, dRow2WeightEq, B] using h
end N4Code
