-- Prove2me | solution 1 for RMT.sum_upperTriangleQuadraticCoeff_sq_le_four_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:22.420851+00:00
-- url     : https://prove2.me/submissions/0f122863-f91a-4341-aeef-bbb12895f87c

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_f4.hex_18.Thm_RMT_sum_upperTriangleQuadraticCoeff_sq_le_four_norm_pow_four

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    (∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2) ≤ 4 := by
  have hsum := sum_upperTriangleQuadraticCoeff_sq_le_four_norm_pow_four x
  have hx4 : ‖x‖ ^ 4 ≤ 1 := by
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg x, hx]
    have hsq_nonneg : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    have hpow : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
    rw [hpow]
    nlinarith [sq_nonneg (‖x‖ ^ 2), hx2, hsq_nonneg]
  calc
    (∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2) ≤
        4 * ‖x‖ ^ 4 := hsum
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hx4 (by norm_num : (0 : ℝ) ≤ 4)
    _ = 4 := by ring
end RMT
