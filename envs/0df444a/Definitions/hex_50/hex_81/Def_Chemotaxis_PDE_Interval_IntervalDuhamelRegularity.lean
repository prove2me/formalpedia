-- Prove2me | Definitions.hex_50.hex_81.Def_Chemotaxis_PDE_Interval_IntervalDuhamelRegularity
-- name    : Chemotaxis_PDE_Interval_IntervalDuhamelRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:24.76747+00:00
-- url     : https://prove2.me/theorems/50817bab-5691-5cc1-9867-100ce011df2d
-- title:
--   Uniform eigenvalue bound for the integrated heat kernel
-- statement:
--   For every $\lambda\geq0$ and $t\geq0$, the exponential kernel satisfies the auxiliary estimate
--   $$
--   \lambda\int_0^t e^{-(t-s)\lambda}\,ds=1-e^{-t\lambda}\leq1.
--   $$
--
--   The estimate bounds the time integral uniformly after multiplication by one eigenvalue, including the zero eigenvalue. On the unit interval it applies to each Neumann cosine eigenvalue $\lambda=(n\pi)^2$.
-- source:
--   Chemotaxis/PDE/Interval/IntervalDuhamelRegularity.lean, lines 99-144, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Real
noncomputable section
namespace Chemotaxis.IntervalDuhamelRegularity
/-- **Parabolic gain.**  For `λ ≥ 0` and `t ≥ 0`, the `λ`-weighted time integral
`λ ∫₀ᵗ e^{−(t−s)λ} ds = 1 − e^{−tλ} ≤ 1`.  The eigenvalue weight `λ = (nπ)²`
multiplying the heat factor is absorbed by the time integral, with a `1`-uniform
bound — this is the cancellation that kills the naive `(t−s)^{−1}` blow-up at
`s = t`. -/
theorem parabolicGain_le_one {lam t : ℝ} (hlam : 0 ≤ lam) (_ht : 0 ≤ t) :
    lam * (∫ s in (0:ℝ)..t, Real.exp (-(t - s) * lam)) ≤ 1 := by
  -- ∫₀ᵗ e^{−(t−s)λ} ds = (1 − e^{−tλ}) / λ  (λ > 0); the λ-multiple is 1 − e^{−tλ}.
  rcases eq_or_lt_of_le hlam with hlam0 | hlampos
  · -- λ = 0: the product is 0 ≤ 1.
    simp [← hlam0]
  · -- λ > 0.  Compute the integral via the antiderivative s ↦ e^{−(t−s)λ}/λ.
    have hint : (∫ s in (0:ℝ)..t, Real.exp (-(t - s) * lam))
        = (1 - Real.exp (-t * lam)) / lam := by
      have hderiv : ∀ s : ℝ,
          HasDerivAt (fun s : ℝ => Real.exp (-(t - s) * lam) / lam)
            (Real.exp (-(t - s) * lam)) s := by
        intro s
        have harg : HasDerivAt (fun s : ℝ => -(t - s) * lam) lam s := by
          have h1 : HasDerivAt (fun s : ℝ => -(t - s)) 1 s := by
            have : HasDerivAt (fun s : ℝ => s - t) 1 s := by
              simpa using (hasDerivAt_id s).sub_const t
            refine this.congr_of_eventuallyEq ?_
            filter_upwards with y using by ring
          simpa using h1.mul_const lam
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(t - s) * lam))
            (Real.exp (-(t - s) * lam) * lam) s := harg.exp
        have := hexp.div_const lam
        have hlam_ne : lam ≠ 0 := ne_of_gt hlampos
        simpa [mul_div_assoc, mul_div_cancel_right₀, hlam_ne] using this
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s)
        (by
          apply Continuous.intervalIntegrable
          fun_prop)]
      simp only [sub_self, neg_zero, zero_mul, Real.exp_zero]
      rw [show -(t - 0) * lam = -t * lam by ring]
      ring
    rw [hint]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlampos
    rw [mul_div_assoc']
    rw [mul_comm lam (1 - Real.exp (-t * lam)), mul_div_assoc,
      div_self hlam_ne, mul_one]
    -- 1 − e^{−tλ} ≤ 1 since e^{−tλ} ≥ 0.
    have : 0 ≤ Real.exp (-t * lam) := Real.exp_nonneg _
    linarith
end Chemotaxis.IntervalDuhamelRegularity
end
end


