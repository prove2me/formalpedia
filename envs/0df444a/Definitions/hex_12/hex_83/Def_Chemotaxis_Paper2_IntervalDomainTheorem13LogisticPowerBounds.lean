-- Prove2me | Definitions.hex_12.hex_83.Def_Chemotaxis_Paper2_IntervalDomainTheorem13LogisticPowerBounds
-- name    : Chemotaxis_Paper2_IntervalDomainTheorem13LogisticPowerBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:35.313135+00:00
-- url     : https://prove2.me/theorems/1283c168-69e4-51a7-a7ed-5c1ce5efc4c5
-- title:
--   Scalar and weighted-gradient absorption remainders for strict damping
-- statement:
--   For moment exponents $r,s$, coefficient $A$, and absorption parameter $\varepsilon$, the scalar remainder is defined by
--   $$
--   \mathcal R(r,s,A,\varepsilon)=\frac{\bigl[A/(\varepsilon s/r)^{r/s}\bigr]^{s/(s-r)}}{s/(s-r)}.
--   $$
--   A second remainder uses the weighted elliptic gradient coefficient at exponent $s/(s-r)$, the corresponding weight factor, and the half-budget $\varepsilon/2$. Its final expression is not fully visible in the supplied excerpt. The strict first alternative uses the moment powers $P+m-1$, $P+m-1+\gamma$, and $P+\alpha$, with weight exponent $\beta$. The strict second alternative uses $P+2m-2$ and $P+\alpha$, with weight exponent $2\beta-1$ and gradient absorption parameter $(P-1)/2$.
--
--   Their role is to record parameter-dependent, time-independent remainders for absorbing the lower moment and weighted-gradient contributions in the two strict damping regimes.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13LogisticPowerBounds.lean, lines 171-614, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_31.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainWeightedGradientEstimate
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2
/-- The parameter-only remainder in the scalar moment absorption estimate. -/
def integralRpowAbsorbConstant (r s A eps : ℝ) : ℝ :=
  ((A / (eps * (s / r)) ^ (r / s)) ^ (s / (s - r))) /
    (s / (s - r))
/-- The parameter-only remainder in the weighted-gradient absorption estimate. -/
def weightedGradientMomentAbsorbConstant
    (p : CM2Params) (r s beta eps : ℝ) : ℝ :=
  let q : ℝ := s / (s - r)
  let eps1 : ℝ := eps / 2
  let d : ℝ := (eps1 * (s / r)) ^ (r / s)
  let A : ℝ := 1 / (d ^ q * q)
  let B : ℝ := A * (Theta_beta beta) ^ q *
    intervalDomainWeightedGradientConstant p q
  ((B / (eps1 * (s / (p.γ * q))) ^ ((p.γ * q) / s)) ^
      (s / (s - p.γ * q))) / (s / (s - p.γ * q))
/-- The autonomous damping remainder in the strict alternative (ii). -/
def strongCaseIIDampingConstant (p : CM2Params) (P : ℝ) : ℝ :=
  let r2 : ℝ := P + 2 * p.m - 2
  let s : ℝ := P + p.α
  let beta' : ℝ := 2 * p.β - 1
  let epsG : ℝ := (P - 1) / 2
  let Cmix : ℝ := |p.χ₀| * (P - 1)
  let Cj : ℝ := Cmix ^ 2 / (4 * epsG)
  let epsJ : ℝ := p.b / (2 * (Cj + 1))
  Cj * weightedGradientMomentAbsorbConstant p r2 s beta' epsJ +
    integralRpowAbsorbConstant P s (p.a + 1) (p.b / 2)
/-- The autonomous damping remainder in the strict alternative (i). -/
def strongCaseIDampingConstant (p : CM2Params) (P : ℝ) : ℝ :=
  let r0 : ℝ := P + p.m - 1
  let rb : ℝ := r0 + p.γ
  let s : ℝ := P + p.α
  let k : ℝ := p.χ₀ * (P - 1) / r0
  let Cj : ℝ := k * p.β
  let Cb : ℝ := k * p.ν
  let epsJ : ℝ := p.b / (4 * (Cj + 1))
  Cj * weightedGradientMomentAbsorbConstant p r0 s p.β epsJ +
    integralRpowAbsorbConstant rb s Cb (p.b / 4) +
      integralRpowAbsorbConstant P s (p.a + 1) (p.b / 2)
end Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
end
end


