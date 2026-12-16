-- Prove2me | Definitions.hex_5a.hex_09.Def_Chemotaxis_PDE_Interval_IntervalAgmonInterpolation
-- name    : Chemotaxis_PDE_Interval_IntervalAgmonInterpolation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:41.64751+00:00
-- url     : https://prove2.me/theorems/5a09d892-545b-5ba8-af00-91e5f939837a
-- title:
--   Uniform Positive Agmon-Type Interpolation Inequality on the Unit Interval
-- statement:
--   For a function $f$ on $[0,1]$ let $\bar f$ denote its extension by $0$ to $\mathbb R$. All integrals are over $(0,1)$ and $|f'|$ denotes the absolute value of the derivative of $\bar f$, which is the ordinary derivative at interior points. The bundle defines the following property, which is a statement to be hypothesized and is not asserted as a theorem here. It says that for every real $q>1$ and every $\varepsilon>0$ there is a constant $C_\varepsilon>0$, chosen before any function is supplied, such that for every function $f$ on $[0,1]$ that is strictly positive at every point of $[0,1]$ and whose zero extension $\bar f$ is of class $C^2$ on $[0,1]$, $$\int_0^1 f^{q}\,dx\le\varepsilon\int_0^1 f^{q-2}\,|f'|^{2}\,dx+C_\varepsilon\left(\int_0^1 f\,dx\right)^{q}.$$
--
--   The quantifier order is part of the definition. The constant $C_\varepsilon$ depends only on $q$ and $\varepsilon$ and not on $f$. The $C^2$ requirement on the closed interval is a hypothesis of the property.
--
--   The property is a uniform interpolation inequality that controls the $q$-th power integral of a positive profile by a weighted gradient dissipation term with an arbitrarily small coefficient $\varepsilon$ and by a power of the mass. The same constant serves for every admissible profile, so for a family of positive slices it applies uniformly across the family.
-- source:
--   Chemotaxis/PDE/Interval/IntervalAgmonInterpolation.lean, lines 662-685, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Uniform positive one-dimensional Agmon/Gagliardo-Nirenberg frontier on
the unit interval.

The constant is chosen from `q` and `eps` before the particular positive
slice `f` is supplied.  This is the quantifier order needed by classical
solution slices, whose `LpMassGradientInterpolationEstimate` must use one
constant for all `t ∈ (0,T)`.

The `ContDiffOn ℝ 2` hypothesis is intentionally part of the frontier: the
weaker old `ContinuousOn` plus open-interval differentiability interface did
not carry enough analytic information for the FTC/integrability steps behind
Agmon. -/
def UnitIntervalPositiveAgmonInterpolation : Prop :=
  ∀ q : ℝ, 1 < q →
  ∀ eps : ℝ, 0 < eps →
    ∃ Ceps > 0,
      ∀ f : intervalDomain.Point → ℝ,
        (∀ x, 0 < f x) →
        ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) →
          intervalDomain.integral (fun x => f x ^ q) ≤
            eps * intervalDomain.integral
              (fun x => f x ^ (q - 2) *
                (intervalDomain.gradNorm f x) ^ 2) +
            Ceps * (intervalDomain.integral f) ^ q
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end


