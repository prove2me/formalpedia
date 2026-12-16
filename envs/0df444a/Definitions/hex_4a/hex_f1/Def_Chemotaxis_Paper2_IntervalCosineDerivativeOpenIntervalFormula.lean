-- Prove2me | Definitions.hex_4a.hex_f1.Def_Chemotaxis_Paper2_IntervalCosineDerivativeOpenIntervalFormula
-- name    : Chemotaxis_Paper2_IntervalCosineDerivativeOpenIntervalFormula
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:45.967741+00:00
-- url     : https://prove2.me/theorems/4af1b71a-ccb9-5f4c-901d-0427547a8754
-- title:
--   Cosine coefficients of a right-differentiated flux
-- statement:
--   For every $k\in\{0,1,2,\ldots\}$ and all functions $Q,R\colon\mathbb{R}\to\mathbb{R}$, suppose that $Q$ is continuous on $[0,1]$, that $R$ is Lebesgue integrable on $[0,1]$, and that $Q(0)=Q(1)=0$. If the right derivative of $Q$ exists and equals $R(x)$ at every $x\in(0,1)$, then
--   $$
--   \int_0^1 R(x)\cos(k\pi x)\,dx = k\pi\int_0^1 Q(x)\sin(k\pi x)\,dx.
--   $$
--   The derivative hypothesis requires only that $\lim_{h\downarrow 0}(Q(x+h)-Q(x))/h=R(x)$ at interior points, rather than two-sided differentiability on the closed interval. The auxiliary differentiation identity states that for every such $k$ and every $x\in\mathbb{R}$, the ordinary derivative of $x\mapsto\cos(k\pi x)$ is $-k\pi\sin(k\pi x)$.
--
--   The identity expresses the unnormalized cosine coefficient of the flux derivative as $k\pi$ times the corresponding unnormalized sine coefficient of the flux. The zero endpoint values eliminate the boundary contribution without requiring endpoint derivatives.
-- source:
--   Chemotaxis/Paper2/IntervalCosineDerivativeOpenIntervalFormula.lean, lines 95-151, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_ce.Def_Chemotaxis_Paper2_IntervalDivergenceModeIdentity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.Paper2.IntervalCosineDerivativeOpenInterval
open MeasureTheory intervalIntegral
open scoped Real
open Chemotaxis.Paper2.IntervalDivergenceModeIdentity (sineCoeffs sineCoeffs_pos hasDerivAt_cos_kpi)
/-- **The raw IBP divergence-mode identity, OPEN / within-interval form.**

`∫₀¹ Q'(x)·cos(kπx) = kπ·∫₀¹ Q(x)·sin(kπx)` for `Q` that is

* continuous on the CLOSED `[0,1]`  (`hQcont`),
* right-differentiable on the OPEN `(0,1)` with right-derivative `Q'`
  (`hQderiv` : `HasDerivWithinAt Q (Q' x) (Ioi x) x` for `x ∈ Ioo 0 1`),
* boundary-vanishing `Q 0 = Q 1 = 0`.

This replaces the FALSE ambient closed `HasDerivAt`-on-`uIcc 0 1` hypothesis of
`rawCosCoeff_deriv_eq_kpi_rawSinCoeff` with the SATISFIABLE within-`(0,1)` one,
using the right-derivative integration-by-parts FTC-2. -/
theorem rawCosCoeff_deriv_eq_kpi_rawSinCoeff_open
    {Q Q' : ℝ → ℝ} (k : ℕ)
    (hQcont : ContinuousOn Q (Set.Icc (0 : ℝ) 1))
    (hQderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt Q (Q' x) (Set.Ioi x) x)
    (hQ'int : IntervalIntegrable Q' volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0) :
    (∫ x in (0 : ℝ)..1, Q' x * Real.cos ((k : ℝ) * Real.pi * x))
      = (k : ℝ) * Real.pi *
          ∫ x in (0 : ℝ)..1, Q x * Real.sin ((k : ℝ) * Real.pi * x) := by
  -- `u = cos(kπ·)` (smooth), `u' = −kπ sin(kπ·)`; `v = Q`, `v' = Q'`.
  set u : ℝ → ℝ := fun y => Real.cos ((k : ℝ) * Real.pi * y) with hu_def
  set u' : ℝ → ℝ := fun y => -((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * y)
    with hu'_def
  have hzo : (0 : ℝ) ≤ 1 := by norm_num
  -- continuity of `u` on `[0,1]` and right-derivative of `u` on `(0,1)`.
  have hucont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.continuousOn; fun_prop
  have huderiv : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivWithinAt u (u' x) (Set.Ioi x) x := by
    intro x _; exact (hasDerivAt_cos_kpi k x).hasDerivWithinAt
  have hu'_int : IntervalIntegrable u' volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  -- recast hypotheses onto `[[0,1]]` / `Ioo (min 0 1) (max 0 1)`.
  have hucont' : ContinuousOn u (Set.uIcc (0 : ℝ) 1) := by
    rwa [Set.uIcc_of_le hzo]
  have hQcont' : ContinuousOn Q (Set.uIcc (0 : ℝ) 1) := by
    rwa [Set.uIcc_of_le hzo]
  have hQderiv' : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivWithinAt Q (Q' x) (Set.Ioi x) x := by
    intro x hx
    rw [min_eq_left hzo, max_eq_right hzo] at hx
    exact hQderiv x hx
  -- IBP (right-derivative FTC-2): `∫ u·Q' = u 1·Q 1 − u 0·Q 0 − ∫ u'·Q`.
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hucont' hQcont' huderiv hQderiv' hu'_int hQ'int
  rw [hQ0, hQ1] at hibp
  simp only [mul_zero, sub_zero, zero_sub] at hibp
  -- commute and read off, exactly as in the closed-version proof.
  have hcomm : (∫ x in (0 : ℝ)..1, Q' x * u x)
      = ∫ x in (0 : ℝ)..1, u x * Q' x := by
    refine intervalIntegral.integral_congr (fun x _ => ?_); ring
  rw [hcomm, hibp]
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [hu'_def]; ring
end Chemotaxis.Paper2.IntervalCosineDerivativeOpenInterval
end
end


