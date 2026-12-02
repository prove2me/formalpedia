-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameEvenCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:47.938091+00:00
-- url     : https://prove2.me/submissions/a927c439-e245-41b7-8c4c-e2f58b2775d6

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_74.hex_8a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) :
    frameEvenCoeff k ≤ frameEvenCoeff 0 / (2 * π) ^ (2 * k) := by
  have hterms (m : ℕ) :
      2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2) ≤
        (2 / (2 * π * (m + 1 : ℝ)) ^ 2) / (2 * π) ^ (2 * k) := by
    have hb : 0 < 2 * π * (m + 1 : ℝ) := by positivity
    have hbase : 2 * π ≤ 2 * π * (m + 1 : ℝ) := by
      calc 2 * π = 2 * π * 1 := by ring
           _ ≤ 2 * π * (m + 1 : ℝ) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      _ = (2 / (2 * π * (m + 1 : ℝ)) ^ 2) /
          (2 * π * (m + 1 : ℝ)) ^ (2 * k) := by rw [pow_add, div_mul_eq_div_div, div_right_comm]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ Real.two_pi_pos.le hbase _)
  have hsum := (summable_frameEvenCoeff k).tsum_le_tsum hterms
    ((summable_frameEvenCoeff 0).div_const ((2 * π) ^ (2 * k)))
  simpa only [frameEvenCoeff, Nat.mul_zero, zero_add, tsum_div_const] using hsum
end UnitaryProducts.Corrector
