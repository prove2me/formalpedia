-- Prove2me | Definitions.hex_aa.hex_ca.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionNonlinearSnapshot
-- name    : Chemotaxis_Paper3_IntervalDomainFluxExpansionNonlinearSnapshot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:46.708395+00:00
-- url     : https://prove2.me/theorems/aaca557d-488a-5e0f-93fe-d0d0c4d9291d
-- title:
--   Uniform flux and quadratic coefficient constants for linear density dependence
-- statement:
--   These definitions introduce an $L^2$ flux constant $K_{\mathrm{flux}}$ and a full quadratic coefficient constant $K_{\mathrm{quad}}$ for $m=1$. The flux constant uses the ceiling $U=u_*+1$ and expresses the bounded signal factors through one common constant $C$. For the chemotactic amplitude $\chi_0$ and the logistic Taylor constant $K_{\mathrm{log}}$, the full constant is
--   $$
--   K_{\mathrm{quad}}=2\sqrt{2}\left(|\chi_0|K_{\mathrm{flux}}+K_{\mathrm{log}}\right).
--   $$
--
--   The flux constant is independent of both the trajectory and the strong-norm ball radius. The full constant combines the chemotactic flux and logistic Taylor contributions to the nonlinear coefficient estimate.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFluxExpansionNonlinearSnapshot.lean, lines 17-37, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Definitions.hex_24.hex_b8.Def_Chemotaxis_Paper3_IntervalDomainLocalNemytskiiBounds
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
noncomputable section
/-- Uniform route-(a) flux constant after all bounded factors have been
expressed through one common signal constant `C`.  It is independent of the
trajectory and of the strong-ball radius. -/
def paper3FluxExpansionL2Constant
    (p : CM2Params) (uStar vStar C : ℝ) : ℝ :=
  let U := uStar + 1
  let qStar := paper3SensitivityFactor p.β vStar
  let Cq := 2 * p.β * C
  let K0 := |qStar| * C + |qStar| * C +
    Cq * (2 * C) + U * Cq * (2 * C)
  Real.sqrt 2 *
    (Real.sqrt 2 *
      (Real.sqrt 2 * (K0 + |qStar| * C) + U * |qStar| * C) +
        U * Cq * (2 * C))
/-- Uniform full nonlinear coefficient constant associated with the chosen
signal and logistic Taylor constants. -/
def paper3FluxExpansionFullQuadraticConstant
    (p : CM2Params) (uStar vStar C Klog : ℝ) : ℝ :=
  2 * Real.sqrt 2 *
    (|p.χ₀| * paper3FluxExpansionL2Constant p uStar vStar C + Klog)
end
end Chemotaxis.Paper3
end


