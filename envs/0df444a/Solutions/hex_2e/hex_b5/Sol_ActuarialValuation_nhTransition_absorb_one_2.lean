-- Prove2me | solution 2 for ActuarialValuation.nhTransition_absorb_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:10.105946+00:00
-- url     : https://prove2.me/submissions/19270349-9841-4e0e-8236-fef8789396de

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_d5.hex_b1.Def_actuarial_nhTransition
open ActuarialValuation
set_option maxHeartbeats 120000
theorem solution (a b p s t : ℝ) : nhTransition a b p s t 1 1=1 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
