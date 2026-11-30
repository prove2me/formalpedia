-- Prove2me | solution 1 for P2M_N4Code_linY3_true_iff__d6e9ba8ddd88
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:41.718603+00:00
-- url     : https://prove2.me/submissions/58b32c21-6661-4ba0-8fd1-1a247ac223af

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_ef.hex_ae.Thm_N4Code_linear_w3_pos_of_true
import Theorems.hex_ed.hex_31.Thm_N4Code_linY3_weights_true
import Theorems.hex_60.hex_12.Thm_N4Code_linY3_true_weights
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (hn3 : 0 < n3) (hpar : Even (n5 + n6)) (ht : y ⟨0, by omega⟩ = true)
    (hd : dCode (linearCode n3 n5 n6) y = d) (_hge : 2 * d ≥ n3 + n5) (hn56 : n5 ≤ n6) :
    linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ↔
      w_i (linearCode n3 n5 n6) 3 y = d - (n5 + n6) / 2 ∧
      w_i (linearCode n3 n5 n6) 6 y = (n5 + n6) / 2 - w_i (linearCode n3 n5 n6) 5 y ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≥ 2 * d - n3 - n6 ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≤ n3 + 2 * n5 + n6 - 2 * d := by
  let t0 : Fin (n3 + n5 + n6) := ⟨0, by omega⟩
  have hcol : linearCode n3 n5 n6 t0 = col3 := by
    simp [t0, linearCode, hn3]
  constructor
  · intro hy
    exact linY3_true_weights y t0 hcol ht hpar hy hd
  · intro hw
    rcases hpar with ⟨k, hk⟩
    have hkdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by decide : 0 < 2)
    have hS : (n5 + n6) / 2 = k := by
      rw [hk, ← two_mul k, hkdiv]
    let w3 := w_i (linearCode n3 n5 n6) 3 y
    let w5 := w_i (linearCode n3 n5 n6) 5 y
    let w6 := w_i (linearCode n3 n5 n6) 6 y
    have hw3k : w3 = d - k := by
      have : w3 = d - (n5 + n6) / 2 := by simpa [w3] using hw.1
      rw [hS] at this
      exact this
    have hw6k : w6 = k - w5 := by
      have : w6 = (n5 + n6) / 2 - w5 := by simpa [w3, w5, w6] using hw.2.1
      rw [hS] at this
      exact this
    have hw5le : w5 ≤ n5 := by
      simpa [w5, linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
    have hw6le : w6 ≤ n6 := by
      simpa [w6, linear_count_6] using (w_i_le_count (linearCode n3 n5 n6) 6 y)
    have hw3pos : 1 ≤ w3 := by
      simpa [w3] using (linear_w3_pos_of_true y t0 hcol ht)
    have hkd : k < d := by
      have : 1 ≤ d - k := by simpa [hw3k] using hw3pos
      exact Nat.lt_of_sub_pos (lt_of_lt_of_le (by norm_num : 0 < 1) this)
    -- w5 ≤ k via the dRow1 < d contradiction
    have hw5leK : w5 ≤ k := by
      by_contra h
      have hw5gt : k < w5 := by omega
      have hw6zero : w6 = 0 := by
        rw [hw6k, Nat.sub_eq_zero_of_le (le_of_lt hw5gt)]
      have hd2lt : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y < d := by
        have hsum56 : (n5 - w5) + n6 = (n5 + n6) - w5 :=
          (Nat.sub_add_comm (n := n5) (m := n6) (k := w5) hw5le).symm
        have hsum2k : (n5 + n6) - w5 = 2 * k - w5 := by
          rw [hk, two_mul]
        have h2kw : 2 * k - w5 < k := by omega
        rw [linear_dRow1 y]
        change w3 + (n5 - w5) + (n6 - w6) < d
        rw [hw3k, hw6zero]
        simp
        rw [add_assoc, hsum56, hsum2k]
        omega
      have hle1 : dCode (linearCode n3 n5 n6) y ≤ dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by
        unfold dCode
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      have : d < d := by omega
      exact False.elim (lt_irrefl d this)
    have hsum : w5 + w6 = k := by
      rw [hw6k, Nat.add_sub_cancel' hw5leK]
    have hd0 : w3 + w5 + w6 = d := by
      rw [hw3k, add_assoc, hsum]
      omega
    have hdRow0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = w3 + w5 + w6 := by
      simpa [w3, w5, w6] using linear_dRow0 y
    have hdRow0d : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = d := by
      rw [hdRow0]
      exact hd0
    have he0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
        dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by
      have hdRow1 : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y = w3 + (n5 - w5) + (n6 - w6) := by
        simpa [w3, w5, w6] using linear_dRow1 y
      have hsum56 : (n5 - w5) + (n6 - w6) = k := by
        have h1 : (n5 - w5) + (n6 - w6) = (n5 + n6) - (w5 + w6) := by omega
        rw [h1, hsum, hk]
        omega
      calc
        dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = w3 + w5 + w6 := hdRow0
        _ = w3 + k := by
          rw [add_assoc, hsum]
        _ = w3 + (n5 - w5) + (n6 - w6) := by rw [add_assoc, hsum56]
        _ = dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := hdRow1.symm
    have he2 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
      have h2 : d ≤ dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
        have hdCode_le : dCode (linearCode n3 n5 n6) y ≤ dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
          unfold dCode
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        rwa [hd] at hdCode_le
      rw [hdRow0d]
      exact h2
    have he3 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
      have h2 : d ≤ dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
        have hdCode_le : dCode (linearCode n3 n5 n6) y ≤ dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
          unfold dCode
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        rwa [hd] at hdCode_le
      rw [hdRow0d]
      exact h2
    exact linY3_weights_true y t0 hcol ht he0 he2 he3
end N4Code
