-- Prove2me | solution 1 for Auto.aux_reductionSigmaScalePair_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:56:16.19314+00:00
-- url     : https://prove2.me/submissions/74af6bfa-cea9-4b47-a4f0-9e3f1f963ed8

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ) (r : ℤ) :
    Real.sqrt ((aux_reductionSigmaScalePair D h 0 r) ^ 2 +
      (aux_reductionSigmaScalePair D h 1 r) ^ 2) = (2 : ℝ) ^ h * D.a r := by
  have hpos : 0 < (2 : ℝ) ^ h * D.a r :=
    mul_pos (pow_pos (by norm_num) _) (D.a_spaced r).1
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  rw [show aux_reductionSigmaScalePair D h 0 r =
    (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r) by rfl]
  rw [show aux_reductionSigmaScalePair D h 1 r =
    (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r) by rfl]
  have hsq : ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r)) ^ 2 +
      ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r)) ^ 2 =
        ((2 : ℝ) ^ h * D.a r) ^ 2 := by
    have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, hsqrt]
    calc
      ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r)) ^ 2 +
          ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r)) ^ 2 =
          (Real.sqrt 2)⁻¹ ^ 2 *
            (((2 : ℝ) ^ h * D.a r) ^ 2 + ((2 : ℝ) ^ h * D.a r) ^ 2) := by ring
      _ = (Real.sqrt 2)⁻¹ ^ 2 * (2 * ((2 : ℝ) ^ h * D.a r) ^ 2) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * ((2 : ℝ) ^ h * D.a r) ^ 2) := by rw [hinv_sq]
      _ = ((2 : ℝ) ^ h * D.a r) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
end Auto
