-- Prove2me | solution 1 for NUS.exp_neg_eight_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:39:45.792803+00:00
-- url     : https://prove2.me/submissions/fe884a2e-40fd-4140-9c7b-e6260fc30fbb

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
namespace NUS
theorem _root_.solution : Real.exp (-8) ≤ (1 / 256 : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    (convert Real.add_one_le_exp 1 using 1; norm_num)
  have hp : (256 : ℝ) ≤ Real.exp 1 ^ (8 : ℕ) := by
    calc (256 : ℝ) = 2 ^ (8 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 8
  have he : (256 : ℝ) ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    simpa using hp
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos 8) (by norm_num)).2 he
end NUS
