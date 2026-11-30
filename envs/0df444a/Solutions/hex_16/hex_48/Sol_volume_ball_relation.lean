-- Prove2me | solution 1 for volume_ball_relation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:33.449917+00:00
-- url     : https://prove2.me/submissions/bc281e6d-3b2d-4c7c-a15e-af26144ef369

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_24.hex_a2.Def_Isoperimetric_BrunnMinkowski
import Definitions.hex_f7.hex_7c.Def_Isoperimetric_Isoperimetric

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution {d : ℕ} {ε : ℝ} :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ε) ^ ((d:ℝ)+1)⁻¹
    = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ^ ((d:ℝ)+1)⁻¹
      * ENNReal.ofReal ε := by
  simp only [EuclideanSpace.volume_ball, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr (by linarith)), mul_comm]
  congr
  rw [show (d : ℝ) + 1 = (↑(d + 1) : ℝ) by simp]
  exact ENNReal.pow_rpow_inv_natCast (by linarith) (ENNReal.ofReal ε)
