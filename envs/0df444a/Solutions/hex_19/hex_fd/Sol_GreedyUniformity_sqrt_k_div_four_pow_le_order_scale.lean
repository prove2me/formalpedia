-- Prove2me | solution 1 for GreedyUniformity.sqrt_k_div_four_pow_le_order_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:42:55.414164+00:00
-- url     : https://prove2.me/submissions/2bf57c06-ca1f-4993-ab6d-b95a2a8a1c06

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
public import Theorems.hex_e6.hex_bb.Thm_GreedyUniformity_sqrt_k_le_sqrt_log_order_div_sqrt_log_two
public import Theorems.hex_39.hex_ed.Thm_GreedyUniformity_inv_two_pow_sq_le_four_div_order_sq

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    Real.sqrt (k : ℝ) / (4 ^ k : ℝ) ≤
      (4 / Real.sqrt (Real.log 2)) *
        (Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
          (mixedSpiderTunedOrder k : ℝ) ^ 2) := by
  have hsqrt :=
    sqrt_k_le_sqrt_log_order_div_sqrt_log_two hk
  have hden := inv_two_pow_sq_le_four_div_order_sq hk
  have hsqrt0 : 0 ≤ Real.sqrt (k : ℝ) := by positivity
  have hlog0 :
      0 ≤ Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
        Real.sqrt (Real.log 2) := by positivity
  have hmul :=
    mul_le_mul hsqrt hden (by positivity) hlog0
  have hfour :
      (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 := by
    calc
      (4 ^ k : ℝ) = (((2 : ℝ) ^ 2) ^ k) := by norm_num
      _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (k * 2) := by rw [Nat.mul_comm]
      _ = ((2 : ℝ) ^ k) ^ 2 := by rw [pow_mul]
  rw [hfour]
  calc
    Real.sqrt (k : ℝ) / (2 ^ k : ℝ) ^ 2 =
        Real.sqrt (k : ℝ) * (1 / (2 ^ k : ℝ) ^ 2) := by ring
    _ ≤
        (Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
          Real.sqrt (Real.log 2)) *
        (4 / (mixedSpiderTunedOrder k : ℝ) ^ 2) := hmul
    _ =
        (4 / Real.sqrt (Real.log 2)) *
          (Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
            (mixedSpiderTunedOrder k : ℝ) ^ 2) := by ring
end GreedyUniformity
