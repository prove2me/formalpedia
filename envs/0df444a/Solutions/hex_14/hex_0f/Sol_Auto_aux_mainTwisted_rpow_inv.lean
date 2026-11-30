-- Prove2me | solution 1 for Auto.aux_mainTwisted_rpow_inv
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:42:23.86217+00:00
-- url     : https://prove2.me/submissions/9461559e-d652-4ad2-9591-6c2946519c00

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(q : ℕ) :
    (ENNReal.ofReal (Real.rpow 2 ((q : ℝ) / 4)))⁻¹ =
      ENNReal.ofReal (Real.rpow 2 (-((q : ℝ) / 4))) := by
  show (ENNReal.ofReal ((2 : ℝ) ^ ((q : ℝ) / 4)))⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ (-((q : ℝ) / 4)))
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by norm_num) _), ← Real.rpow_neg (by norm_num)]
