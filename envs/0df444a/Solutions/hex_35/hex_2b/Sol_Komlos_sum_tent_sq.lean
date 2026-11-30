-- Prove2me | solution 1 for Komlos.sum_tent_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:35:16.934999+00:00
-- url     : https://prove2.me/submissions/91c6b54a-9f0f-4386-98cc-6d06fe8e65ba

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_a7.hex_77.Thm_Komlos_card_Icc_neg
public import Theorems.hex_e1.hex_e2.Thm_Komlos_sum_Icc_comp_tent_add_one
public import Theorems.hex_78.hex_19.Thm_Komlos_sum_tent
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) :
    (∑ j ∈ Icc (-(M : ℤ)) M, tent M j ^ 2) * 3 = (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    push_cast
    apply ((congrArg (· * 3) (sum_Icc_comp_tent_add_one M (· ^ 2) (by simp)))).trans
    simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_tent, sum_const, card_Icc_neg,
      nsmul_eq_mul]
    grind
end Komlos
