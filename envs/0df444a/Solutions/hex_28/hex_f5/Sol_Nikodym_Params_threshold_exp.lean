-- Prove2me | solution 1 for Nikodym.Params.threshold_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:58:51.29669+00:00
-- url     : https://prove2.me/submissions/bbfb839a-46d4-42e3-9a06-f313ac45c8fe

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h i : ℕ} (hn : 1 ≤ n) (hih : i ≤ h - 1) :
    ((n * 2 ^ (h - 1) : ℕ) : ℝ) / ((n * 2 ^ i : ℕ) : ℝ) = (2 ^ (h - 1 - i) : ℕ) := by
  have hfactor : n * 2 ^ (h - 1) = n * 2 ^ i * 2 ^ (h - 1 - i) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hih]
  have hnz : ((n * 2 ^ i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (ne_zero_of_one_le hn) (pow_ne_zero _ two_ne_zero)
  rw [hfactor, Nat.cast_mul, mul_div_cancel_left₀ _ hnz]
end Nikodym.Params
