-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.tilted_killed_reward_flip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:09:39.555157+00:00
-- url     : https://prove2.me/submissions/1425dc95-38de-4e2e-aa96-378d836eff80

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Set Kyprianou.Ch08

theorem solution (W : ℝ → ℝ) (θ z : ℝ) :
    (∫ y in (0 : ℝ)..z, Real.exp (θ * y) * W (z-y)) =
      Real.exp (θ * z) * (∫ v in (0 : ℝ)..z, tiltedScale θ W v) := by
  calc
    _ = ∫ y in (0 : ℝ)..z, Real.exp (θ * z) * tiltedScale θ W (z-y) := by
      apply intervalIntegral.integral_congr
      intro y _
      unfold tiltedScale
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left]
      simp
