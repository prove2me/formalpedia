-- Prove2me | solution 2 for TaylorBound.deriv_differentiable_of_contDiff2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:24.627697+00:00
-- url     : https://prove2.me/submissions/6d25a0b5-1a88-4ed0-92ff-5c70bf1bd6b2

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
theorem solution {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id
