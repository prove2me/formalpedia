-- Prove2me | Definitions.hex_80.hex_64.Def_Chemotaxis_Paper2_IntervalDomainJointTimeRegularity
-- name    : Chemotaxis_Paper2_IntervalDomainJointTimeRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:49.998531+00:00
-- url     : https://prove2.me/theorems/806432d2-c704-5d1d-b3dd-a9d572fc8cb6
-- title:
--   Time derivative of a Neumann cosine mode
-- statement:
--   For each Neumann cosine mode on $[0,1]$, with index $n$ and eigenvalue $\lambda_n$, the spectral weight at fixed $x$ is differentiable in time and satisfies
--   $$
--   \frac{d}{dt}\bigl(e^{-t\lambda_n}\cos(n\pi x)\bigr)
--   =-\lambda_n e^{-t\lambda_n}\cos(n\pi x).
--   $$
--
--   This is the individual mode derivative used in the analysis of joint space-time regularity of the spectral heat evolution. It makes no assertion about differentiating the full series.
-- source:
--   Chemotaxis/Paper2/IntervalDomainJointTimeRegularity.lean, lines 118-160, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2c.hex_1d.Def_Chemotaxis_PDE_HeatSemigroup
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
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
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- **Time-differentiability of a single spectral mode weight (positive content).**

Each Neumann cosine mode weight `t ↦ e^{−t λₙ} cos(nπx)` is differentiable in
time with derivative `−λₙ e^{−t λₙ} cos(nπx)`.  This is the elementary
per-mode building block of the joint `(t,x)` regularity of the spectral heat
value: combined with the Gaussian/exponential-in-`n` tail (already used for the
spatial `C²` Weierstrass-M test) it yields term-by-term `∂ₜ` of the series.

We state it as a genuine `HasDerivAt` so it can be fed directly into a future
dominated-differentiation (Leibniz) argument. -/
theorem unitIntervalCosineHeatPointWeight_hasDerivAt_time
    (x : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitIntervalCosineHeatPointWeight s x n)
      (-(unitIntervalCosineEigenvalue n) *
        unitIntervalCosineHeatPointWeight t x n) t := by
  -- `unitIntervalCosineHeatPointWeight s x n
  --    = exp (-s * λₙ) * cos (n π x)`, with `cos (n π x)` constant in `s`.
  have hexp :
      HasDerivAt (fun s : ℝ => Real.exp (-s * unitIntervalCosineEigenvalue n))
        (-(unitIntervalCosineEigenvalue n) *
          Real.exp (-t * unitIntervalCosineEigenvalue n)) t := by
    have hlin :
        HasDerivAt (fun s : ℝ => -s * unitIntervalCosineEigenvalue n)
          (-(unitIntervalCosineEigenvalue n)) t := by
      have h0 : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := by
        have hsimpa := (hasDerivAt_id t).neg
        exact hsimpa
      simpa [mul_comm] using h0.mul_const (unitIntervalCosineEigenvalue n)
    simpa [mul_comm] using hlin.exp
  -- Multiply by the `s`-constant `cos (n π x)`.
  have h := hexp.mul_const (unitIntervalCosineMode n x)
  -- Rewrite both sides into the `unitIntervalCosineHeatPointWeight` shape.
  have hfun :
      (fun s : ℝ =>
          Real.exp (-s * unitIntervalCosineEigenvalue n) *
            unitIntervalCosineMode n x)
        = fun s : ℝ => unitIntervalCosineHeatPointWeight s x n := by
    funext s; rfl
  rw [hfun] at h
  refine h.congr_deriv ?_
  -- derivative value: `-λₙ * (exp(-tλₙ) * cos) = (-λₙ * exp(-tλₙ)) * cos`
  unfold unitIntervalCosineHeatPointWeight
  ring
end
end Chemotaxis.Paper2
end


