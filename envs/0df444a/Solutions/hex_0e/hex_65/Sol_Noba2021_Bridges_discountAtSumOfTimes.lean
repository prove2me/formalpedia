-- Prove2me | solution 1 for Noba2021.Bridges.discountAtSumOfTimes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:32:30.061688+00:00
-- url     : https://prove2.me/submissions/61a0bf87-aa15-4cea-ad51-7e5031b94c8a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (q : ℝ) (s : ℝ≥0) (t : WithTop ℝ≥0) :
    disc q ((s:WithTop ℝ≥0)+t) = disc q (s:WithTop ℝ≥0)*disc q t := by
  cases t with
  | top =>
    rw [add_top]
    have h : disc q (⊤ : WithTop ℝ≥0) = 0 := rfl
    rw [h,mul_zero]
  | coe t =>
    rw [← WithTop.coe_add]
    simp only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe,NNReal.coe_add]
    rw [← Real.exp_add]
    congr 1
    ring
