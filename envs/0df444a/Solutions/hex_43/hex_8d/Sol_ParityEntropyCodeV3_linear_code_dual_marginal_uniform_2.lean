-- Prove2me | solution 2 for ParityEntropyCodeV3.linear_code_dual_marginal_uniform
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:40:55.098836+00:00
-- url     : https://prove2.me/submissions/9cba17c0-938c-439a-89ee-7a4f4628ed3e

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_d2.hex_5a.Thm_ParityEntropyCodeV3_sumRange_add
import Theorems.hex_92.hex_5d.Thm_ParityEntropyCodeV3_sumRange_congr
import Theorems.hex_ba.hex_47.Thm_ParityEntropyCodeV3_sumRange_mul_left
import Theorems.hex_b3.hex_76.Thm_ParityEntropyCodeV3_walsh_orthogonality
import Theorems.hex_b5.hex_ac.Thm_ParityEntropyCodeV3_walsh_zero

open ParityEntropyCodeV3

theorem solution (n S : Nat) (q p : Int) (duals : List Nat)
    (hS : S < 2 ^ n) (hSne0 : S ≠ 0)
    (hduals_lt : ∀ c ∈ duals, c < 2 ^ n)
    (hS_notin : ∀ c ∈ duals, S ≠ c) :
    sumRange (2 ^ n) (fun x => (q + p * dualCodeSum n duals x) * walsh n S x) = 0 := by
  have h1 : sumRange (2 ^ n) (fun x => (q + p * dualCodeSum n duals x) * walsh n S x) =
      q * sumRange (2 ^ n) (fun x => walsh n S x * walsh n 0 x) +
      p * sumRange (2 ^ n) (fun x => dualCodeSum n duals x * walsh n S x) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro x _
    rw [walsh_zero, Int.mul_one, Int.add_mul, Int.mul_assoc]
  rw [h1, walsh_orthogonality n S 0 hS (Nat.pow_pos (by omega)), beq_false_of_ne hSne0]
  simp only [Bool.false_eq_true, ite_false, Int.mul_zero, Int.zero_add]
  suffices sumRange (2 ^ n) (fun x => dualCodeSum n duals x * walsh n S x) = 0 by
    rw [this, Int.mul_zero]
  clear h1
  induction duals with
  | nil =>
    have hzero : ∀ m, sumRange m (fun _ => (0 : Int)) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ j ihj => simp [sumRange, ihj]
    have hcongr : sumRange (2 ^ n) (fun x => dualCodeSum n [] x * walsh n S x) =
        sumRange (2 ^ n) (fun _ => (0 : Int)) := by
      apply sumRange_congr
      intro x _
      simp [dualCodeSum]
    rw [hcongr, hzero]
  | cons c rest ih =>
    have hsplit : sumRange (2 ^ n) (fun x => dualCodeSum n (c :: rest) x * walsh n S x) =
        sumRange (2 ^ n) (fun x => walsh n S x * walsh n c x) +
        sumRange (2 ^ n) (fun x => dualCodeSum n rest x * walsh n S x) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro x _
      simp only [dualCodeSum, Int.add_mul, Int.mul_comm (walsh n c x)]
    rw [hsplit]
    have hc_lt : c < 2 ^ n := hduals_lt c (List.Mem.head rest)
    have hSnec : S ≠ c := hS_notin c (List.Mem.head rest)
    rw [walsh_orthogonality n S c hS hc_lt, beq_false_of_ne hSnec]
    simp only [Bool.false_eq_true, ite_false, Int.zero_add]
    exact ih (fun d hd => hduals_lt d (List.Mem.tail c hd))
             (fun d hd => hS_notin d (List.Mem.tail c hd))
