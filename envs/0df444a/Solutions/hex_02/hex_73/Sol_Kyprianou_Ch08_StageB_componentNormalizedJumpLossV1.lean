-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.componentNormalizedJumpLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:47:31.813316+00:00
-- url     : https://prove2.me/submissions/1f06b3ef-436e-4ca6-8dd9-aa9f72b7983d

import Theorems.hex_99.hex_e8.Thm_Kyprianou_Ch08_StageB_integralNegativeTailEqualsJumpLossV1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [SFinite ν] (d : ℝ) (hd : 0 < d) :
  ((∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal d⁻¹ * ν {z : ℝ | y+z<0} ∂volume)).toReal =
    ((∫⁻ z : ℝ, ENNReal.ofReal (-z) ∂ν)).toReal / d := by
  have hA : Antitone (fun y : ℝ => ν {z : ℝ | y+z<0}) := by
    intro a b hab
    apply measure_mono
    intro z hz
    exact lt_of_le_of_lt (add_le_add_left hab z) hz
  rw [lintegral_const_mul _ hA.measurable, integralNegativeTailEqualsJumpLossV1,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le), div_eq_mul_inv, mul_comm]
