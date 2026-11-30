-- Prove2me | solution 1 for N4Code.linear_e1e3_implies_not_same_parity_3_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:24.299307+00:00
-- url     : https://prove2.me/submissions/8df99c04-b079-4922-9a92-52911972243d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ}
    (y : Word (n3 + n5 + n6))
    (h : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y + 1) :
    ¬ (Even n3 ↔ Even n6) := by
  rw [linear_dRow1, linear_dRow3] at h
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
