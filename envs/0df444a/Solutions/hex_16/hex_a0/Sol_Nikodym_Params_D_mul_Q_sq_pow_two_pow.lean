-- Prove2me | solution 1 for Nikodym.Params.D_mul_Q_sq_pow_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:06:53.652898+00:00
-- url     : https://prove2.me/submissions/39a144b0-d741-4967-bb35-c26e077901b9

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_6b.hex_51.Thm_Nikodym_Params_sum_two_pow_gap
import Theorems.hex_53.hex_21.Thm_Nikodym_Params_Q_pow_le
import Theorems.hex_3b.hex_a6.Thm_Nikodym_Params_Q_pow_mul_exp

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    (D n q i * Q n q i ^ 2) ^ (n * 2 ^ i) ≤ q ^ (2 ^ i) := by
  have hsplit :
      (D n q i * Q n q i ^ 2) ^ (n * 2 ^ i) =
        (∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - j))) *
          (Q n q i ^ (n * 2 ^ i)) ^ 2 := by
    rw [mul_pow, D, ← prod_pow]
    congr 1
    · refine prod_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := (mem_Ico.1 hj).2.le
      exact Q_pow_mul_exp hji
    · rw [← pow_mul, mul_comm 2, pow_mul]
  have hprod :
      (∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - j))) ≤
        ∏ j ∈ Ico 1 i, q ^ (2 ^ (i - j)) :=
    prod_le_prod' fun j _ ↦ pow_le_pow_left' (Q_pow_le hn hq j) _
  have hQi : (Q n q i ^ (n * 2 ^ i)) ^ 2 ≤ q ^ 2 :=
    pow_le_pow_left' (Q_pow_le hn hq i) _
  have hsum : (∏ j ∈ Ico 1 i, q ^ (2 ^ (i - j))) * q ^ 2 = q ^ (2 ^ i) := by
    rw [prod_pow_eq_pow_sum, ← pow_add, sum_two_pow_gap hi, Nat.sub_add_cancel]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hi
  calc
    (D n q i * Q n q i ^ 2) ^ (n * 2 ^ i) = _ := hsplit
    _ ≤ (∏ j ∈ Ico 1 i, q ^ (2 ^ (i - j))) * q ^ 2 := Nat.mul_le_mul hprod hQi
    _ = q ^ (2 ^ i) := hsum
end Nikodym.Params
