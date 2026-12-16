-- Prove2me | Definitions.hex_76.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityVolterra
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityVolterra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:39.909857+00:00
-- url     : https://prove2.me/theorems/76e05fff-c449-5ade-8c7b-391d7f661106
-- title:
--   Mass and integrability of the heat-gradient time convolution
-- statement:
--   For every $r>0$, the function $s\mapsto(r-s)^{-1/2}s^{-1/2}$ is Lebesgue integrable on $[0,r]$ and satisfies
--   $$
--   \int_0^r (r-s)^{-1/2}s^{-1/2}\,ds=\pi.
--   $$
--
--   These auxiliary facts give the exact mass of the convolution of two inverse square-root time kernels and supply the integrability needed for integral comparisons.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityVolterra.lean, lines 22-123, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact mass of the self-convolution of the heat-gradient kernel. -/
theorem intervalIntegral_betaHalf_kernel_eq_pi {r : ℝ} (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r,
        (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) = Real.pi := by
  have htoC :
      ((∫ s in (0 : ℝ)..r,
          (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..r,
          (s : ℂ) ^ ((1 / 2 : ℂ) - 1) *
            ((r : ℂ) - s) ^ ((1 / 2 : ℂ) - 1) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.le] at hs
    have hs0 : 0 ≤ s := hs.1
    have hrs0 : 0 ≤ r - s := sub_nonneg.mpr hs.2
    have h1 :
        (((r - s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          ((r : ℂ) - s) ^ (-(2 : ℂ)⁻¹) := by
      simpa [Complex.ofReal_sub, one_div, neg_div] using
        Complex.ofReal_cpow hrs0 (-(1 / 2 : ℝ))
    have h2 :
        (((s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          (s : ℂ) ^ (-(2 : ℂ)⁻¹) := by
      simpa [one_div, neg_div] using
        Complex.ofReal_cpow hs0 (-(1 / 2 : ℝ))
    calc
      (((r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          (((r - s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
        Complex.ofReal_mul _ _
      _ = ((r : ℂ) - s) ^ (-(2 : ℂ)⁻¹) *
            (s : ℂ) ^ (-(2 : ℂ)⁻¹) := by rw [h1, h2]
      _ = (s : ℂ) ^ ((1 / 2 : ℂ) - 1) *
            ((r : ℂ) - s) ^ ((1 / 2 : ℂ) - 1) := by
        norm_num [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
  apply Complex.ofReal_injective
  rw [htoC]
  have hscaled := Complex.betaIntegral_scaled
    (s := (1 / 2 : ℂ)) (t := (1 / 2 : ℂ)) (a := r) hr
  rw [show ((1 / 2 : ℂ) + (1 / 2 : ℂ) - 1) = 0 by norm_num,
    Complex.cpow_zero, one_mul] at hscaled
  rw [hscaled, Complex.betaIntegral_eq_Gamma_mul_div]
  · rw [show ((1 / 2 : ℂ) + (1 / 2 : ℂ)) = 1 by norm_num,
      Complex.Gamma_one, Complex.Gamma_one_half_eq, div_one,
      ← Complex.cpow_add]
    · norm_num
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · norm_num
  · norm_num
/-- The beta-half kernel is explicitly integrable; this hypothesis is kept
available to every later monotonicity estimate. -/
theorem intervalIntegrable_betaHalf_kernel {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable
      (fun s : ℝ =>
        (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) volume 0 r := by
  have hmid_pos : 0 < r / 2 := by linarith
  have h0mid : (0 : ℝ) ≤ r / 2 := hmid_pos.le
  have hmidr : r / 2 ≤ r := by linarith
  have hs_left :
      IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 (r / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrsub_left_cont :
      ContinuousOn (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)))
        (Set.uIcc (0 : ℝ) (r / 2)) := by
    refine (continuous_const.sub continuous_id).continuousOn.rpow_const ?_
    intro s hs
    left
    rw [Set.uIcc_of_le h0mid] at hs
    have hrs : 0 < r - s := by nlinarith [hs.2, hr]
    simpa using ne_of_gt hrs
  have hleft :
      IntervalIntegrable
        (fun s : ℝ =>
          (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
        volume 0 (r / 2) := by
    simpa [mul_comm] using
      hs_left.mul_continuousOn hrsub_left_cont
  have hrsub_right :
      IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)))
        volume (r / 2) r := by
    refine intervalIntegrable_invSqrt_sub.mono_set (c := r / 2) (d := r) ?_
    intro x hx
    rw [Set.uIcc_of_le hmidr] at hx
    rw [Set.uIcc_of_le hr.le]
    exact ⟨h0mid.trans hx.1, hx.2⟩
  have hs_right_cont :
      ContinuousOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)))
        (Set.uIcc (r / 2) r) := by
    refine continuous_id.continuousOn.rpow_const ?_
    intro s hs
    left
    rw [Set.uIcc_of_le hmidr] at hs
    exact ne_of_gt (hmid_pos.trans_le hs.1)
  have hright :
      IntervalIntegrable
        (fun s : ℝ =>
          (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
        volume (r / 2) r :=
    hrsub_right.mul_continuousOn hs_right_cont
  exact hleft.trans hright
end Chemotaxis.Paper1
end
end


