-- Prove2me | solution 1 for TaylorBound.deriv_differentiable_of_contDiff2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:20.450564+00:00
-- url     : https://prove2.me/submissions/abea9c24-944c-47d8-b58f-e454f09dd2f0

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
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have : ContDiff ℝ 1 (deriv f) := hf.iterate_deriv' 1 1
  exact this.differentiable one_ne_zero
end TaylorBound
