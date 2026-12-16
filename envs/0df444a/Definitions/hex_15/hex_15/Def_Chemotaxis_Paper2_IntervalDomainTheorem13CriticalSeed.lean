-- Prove2me | Definitions.hex_15.hex_15.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed
-- name    : Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:37.986642+00:00
-- url     : https://prove2.me/theorems/1515eecf-9454-59b3-857a-540446886daf
-- title:
--   Finite-exponent competition coefficients in the critical regimes
-- statement:
--   Let $F(P)$ denote the interval critical profile at the finite exponent $P$, with $\Psi(\beta)$ and $\Theta(2\beta-1)$ denoting the respective weight factors. The two competition coefficients are
--   $$
--   \begin{aligned}
--   L_3(P)&=\frac{\chi_0(P-1)}{P-1+m}\bigl[\nu+\Psi(\beta)F(P)\bigr],\\
--   L_4(P)&=\frac{(P-1)\chi_0^2}{4}\,\Theta(2\beta-1)F(P).
--   \end{aligned}
--   $$
--   For each coefficient the collection also defines a time-independent scalar absorption remainder with moment exponents $P$ and $P+\alpha$, input coefficient $a+1$, and damping parameter $b-L_i(P)$ for $i\in\{3,4\}$.
--
--   Their role is to express the competition between chemotactic contributions and logistic damping at the finite exponent used for the initial moment bound.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalSeed.lean, lines 246-264, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ad.hex_c5.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalConstants
import Definitions.hex_12.hex_83.Def_Chemotaxis_Paper2_IntervalDomainTheorem13LogisticPowerBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
/-- The finite-exponent coefficient `F` in paper equation (5.3). -/
def criticalCaseIIICoefficient (p : CM2Params) (P : ℝ) : ℝ :=
  p.χ₀ * (P - 1) / (P - 1 + p.m) *
    (p.ν + Psi_beta p.β * theorem13CriticalProfile p P)
/-- The finite-exponent coefficient `F tilde` in paper equation (5.7). -/
def criticalCaseIVCoefficient (p : CM2Params) (P : ℝ) : ℝ :=
  (P - 1) * p.χ₀ ^ 2 / 4 *
    Theta_beta (2 * p.β - 1) * theorem13CriticalProfile p P
/-- Autonomous damping remainder in critical alternative (iii). -/
def criticalCaseIIIDampingConstant (p : CM2Params) (P : ℝ) : ℝ :=
  integralRpowAbsorbConstant P (P + p.α) (p.a + 1)
    (p.b - criticalCaseIIICoefficient p P)
/-- Autonomous damping remainder in critical alternative (iv). -/
def criticalCaseIVDampingConstant (p : CM2Params) (P : ℝ) : ℝ :=
  integralRpowAbsorbConstant P (P + p.α) (p.a + 1)
    (p.b - criticalCaseIVCoefficient p P)
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
end
end


