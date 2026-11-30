-- Prove2me | solution 1 for Nikodym.Params.two_le_rpow_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:51:44.166053+00:00
-- url     : https://prove2.me/submissions/9c7d1c49-e6f5-4701-9d4f-425e9556e41b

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
theorem _root_.solution {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (2 : ℝ) ≤ (q : ℝ) ^ (1 / (n : ℝ)) := by
  have hhi : 1 ≤ h - 1 := by omega
  have h1 : 1 ≤ 2 ^ (h - 1) :=
    le_trans (by decide : 1 ≤ 2) (Nat.pow_le_pow_right Nat.zero_lt_two hhi)
  have hbase : (2 : ℝ) ^ (n * 2 ^ (h - 1)) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ (2 : ℝ) ^ (n * 2 ^ (h - 1)) := by positivity
  have hexp : 0 ≤ 1 / (n : ℝ) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (2 : ℝ) ^ (2 ^ (h - 1)) := pow_le_pow_right₀ one_le_two h1
    _ = (2 : ℝ) ^ (((n * 2 ^ (h - 1) : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Nat.cast_mul, mul_div_cancel_left₀ _ hn0]
        norm_cast
    _ = ((2 : ℝ) ^ ((n * 2 ^ (h - 1) : ℕ) : ℝ)) ^ (n : ℝ)⁻¹ := by
        rw [div_eq_mul_inv, rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    _ = ((2 : ℝ) ^ (n * 2 ^ (h - 1))) ^ (1 / (n : ℝ)) := by
        rw [rpow_natCast, one_div]
    _ ≤ (q : ℝ) ^ (1 / (n : ℝ)) := rpow_le_rpow hnonneg hbase hexp
end Nikodym.Params
