-- Prove2me | solution 1 for N4Code.linAlpha3_pos_at_m
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:34.845215+00:00
-- url     : https://prove2.me/submissions/676513d8-c4a9-4745-aa92-98009dc31bef

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_ed.hex_31.Thm_N4Code_linY3_weights_true
import Theorems.hex_1d.hex_fa.Thm_N4Code_linear_count_words
import Theorems.hex_bf.hex_43.Thm_N4Code_linAlpha3_eq_two_mul

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 k m : ℕ} (hn3 : 0 < n3)
    (_hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hn56 : n5 ≤ n6) (_hn53 : n5 ≤ n3) (hgt : n5 + 1 < n3) :
    0 < linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ m := by
  have hkmlt : k < m := by
    have h1 : 2 * (m - k) ≥ 1 := by omega
    omega
  have hw3pos : 1 ≤ m - k := by omega
  have hw3idx : m - k ≤ n3 - 1 := by omega
  have hk6 : k ≤ n6 := by omega
  have hcol : linearCode n3 n5 n6 ⟨0, by omega⟩ = col3 := by
    simp [linearCode, hn3]
  have hcount : 0 < (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      y ⟨0, by omega⟩ = true ∧ w_i (linearCode n3 n5 n6) 3 y = m - k ∧
        w_i (linearCode n3 n5 n6) 5 y = 0 ∧ w_i (linearCode n3 n5 n6) 6 y = k).card := by
    rw [linear_count_words n3 n5 n6 (m - k) 0 k hn3 hw3pos]
    have h1 : 0 < Nat.choose (n3 - 1) (m - k - 1) := Nat.choose_pos (by omega)
    have h2 : 0 < Nat.choose n5 0 := by simp
    have h3 : 0 < Nat.choose n6 k := Nat.choose_pos hk6
    positivity
  have hsub : (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      y ⟨0, by omega⟩ = true ∧ w_i (linearCode n3 n5 n6) 3 y = m - k ∧
        w_i (linearCode n3 n5 n6) 5 y = 0 ∧ w_i (linearCode n3 n5 n6) 6 y = k) ⊆
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧ dCode (linearCode n3 n5 n6) y = m ∧
          y ⟨0, by omega⟩ = true) := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hyt, hw3, hw5, hw6⟩
    have hdRow0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
        w_i (linearCode n3 n5 n6) 3 y + w_i (linearCode n3 n5 n6) 5 y +
          w_i (linearCode n3 n5 n6) 6 y := by
      simpa using (linear_dRow0 (n3 := n3) (n5 := n5) (n6 := n6) y)
    have hdRow1 : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y =
        w_i (linearCode n3 n5 n6) 3 y + (n5 - w_i (linearCode n3 n5 n6) 5 y) +
          (n6 - w_i (linearCode n3 n5 n6) 6 y) := by
      simpa using (linear_dRow1 (n3 := n3) (n5 := n5) (n6 := n6) y)
    have hdRow2 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y =
        (n3 - w_i (linearCode n3 n5 n6) 3 y) + w_i (linearCode n3 n5 n6) 5 y +
          (n6 - w_i (linearCode n3 n5 n6) 6 y) := by
      simpa using (linear_dRow2 (n3 := n3) (n5 := n5) (n6 := n6) y)
    have hdRow3 : dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y =
        (n3 - w_i (linearCode n3 n5 n6) 3 y) + (n5 - w_i (linearCode n3 n5 n6) 5 y) +
          w_i (linearCode n3 n5 n6) 6 y := by
      simpa using (linear_dRow3 (n3 := n3) (n5 := n5) (n6 := n6) y)
    have hd0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = m := by
      rw [hdRow0, hw3, hw5, hw6]
      omega
    have hd1 : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y = m := by
      rw [hdRow1, hw3, hw5, hw6]
      omega
    have hd2 : m ≤ dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
      rw [hdRow2, hw3, hw5, hw6]
      omega
    have hd3 : m ≤ dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
      rw [hdRow3, hw3, hw5, hw6]
      omega
    have hY : linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by
      apply linY3_weights_true y ⟨0, by omega⟩ hcol hyt
      · rw [hd0, hd1]
      · rw [hd0]
        exact hd2
      · rw [hd0]
        exact hd3
    have hdC : dCode (linearCode n3 n5 n6) y = m := by
      change min (dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
          (min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
            (min (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y))) =
          m
      rw [hd0, hd1]
      rw [min_eq_left (le_min hd2 hd3)]
      simp
    exact Finset.mem_filter.mpr ⟨by simp, ⟨hY, hdC, hyt⟩⟩
  have hcard : 0 < (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧ dCode (linearCode n3 n5 n6) y = m ∧
        y ⟨0, by omega⟩ = true).card :=
    lt_of_lt_of_le hcount (Finset.card_le_card hsub)
  rw [linAlpha3_eq_two_mul m hn3]
  positivity
end N4Code
