-- Prove2me | solution 1 for N4Code.linear_e2e0_implies_not_same_parity_3_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:33.484544+00:00
-- url     : https://prove2.me/submissions/6dbe4d70-c229-4068-9b3c-c2618473266f

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ}
    (y : Word (n3 + n5 + n6))
    (h : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) :
    ¬ (Even n3 ↔ Even n6) := by
  rw [linear_dRow0, linear_dRow2] at h
  have hw3le : w_i (linearCode n3 n5 n6) 3 y ≤ n3 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 3 y) (le_of_eq linear_count_3)
  have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 5 y) (le_of_eq linear_count_5)
  have hw6le : w_i (linearCode n3 n5 n6) 6 y ≤ n6 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 6 y) (le_of_eq linear_count_6)
  intro hiff
  by_cases hn3 : Even n3
  · rcases hn3 with ⟨k3, hk3⟩
    have hn6 : Even n6 := hiff.mp (by exact ⟨k3, hk3⟩)
    rcases hn6 with ⟨k6, hk6⟩
    omega
  · have hn3' : Odd n3 := Nat.not_even_iff_odd.mp hn3
    have hn6' : ¬ Even n6 := mt hiff.mpr hn3
    have hn6'' : Odd n6 := Nat.not_even_iff_odd.mp hn6'
    rcases hn3' with ⟨k3, hk3⟩
    rcases hn6'' with ⟨k6, hk6⟩
    omega
end N4Code
