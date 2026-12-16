-- Prove2me | Definitions.hex_e8.hex_8f.Def_Chemotaxis_Paper3_IntervalDomainMExplicitPositiveTimeC1
-- name    : Chemotaxis_Paper3_IntervalDomainMExplicitPositiveTimeC1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:00:04.21147+00:00
-- url     : https://prove2.me/theorems/e88f7452-e2e4-5fd1-a973-8218449dd654
-- title:
--   Positive-time spatial derivative constants for the nonlinear mild formulation
-- statement:
--   For general $m$ on the unit interval, the bundle defines four constants for the Neumann mild formulation, parametrized by the lower and upper density bounds $c$ and $M$, the time horizon $T$, the positive-time cutoff $\tau$, and, for the first two constants, the Hölder exponent $\theta$. They govern the time Hölder bound for the nonlinear chemotactic flux, the uniform spatial derivative bound for its Duhamel contribution, the spatial derivative bound for the mild density, and the uniform spatial derivative bound for the eliminated flux. Writing $H_Q$ for the flux Hölder constant and $D_Q$ for the derivative constant of its Duhamel contribution, the definitions use the respective inputs
--   $$
--   H_Q(c,M,T,\theta,\tau/2),\qquad D_Q(c,M,T,1/4,\tau).
--   $$
--   The first is used in the Duhamel derivative bound and the second in the density derivative bound. The formula for the eliminated flux derivative then uses the density derivative constant. The supplied excerpts do not display the four complete formulas.
--
--   The constants specify how positive-time regularity bounds are passed from the nonlinear flux to the differentiated mild density and then to the differentiated eliminated flux.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMExplicitPositiveTimeC1.lean, lines 84-642, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_bf.hex_e0.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSecondDerivCtheta
import Definitions.hex_dd.hex_c8.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildHolderBootstrap
import Definitions.hex_1c.hex_92.Def_Chemotaxis_Paper2_IntervalResolverWeakLapBound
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Explicit Holder constant for the faithful nonlinear chemotaxis flux. -/
def paper3ChemFluxMPositiveTimeHolderConstant
    (p : CM2Params) (c M T theta tau : ℝ) : ℝ :=
  let Hu := conjugateMildMHolderConstant p M T theta tau
  let G := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let Hg := (2 : ℝ) ^ (1 - theta) *
      Real.sqrt (∑' k : ℕ,
        (Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverGradHolderWeight
          p theta k) ^ 2) * (2 * (p.ν * M ^ p.γ))
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  (Lm * Hu) * G + A * Hg + A * G * p.β * G
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Explicit uniform bound for the differentiated faithful chemotaxis
Duhamel leg. -/
def paper3ChemDuhamelMDerivPositiveTimeConstant
    (p : CM2Params) (c M T theta tau : ℝ) : ℝ :=
  let CQ := M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)))
  let HQ := paper3ChemFluxMPositiveTimeHolderConstant
    p c M T theta (tau / 2)
  let Cmix := 5 * Real.sqrt 2 / 2
  let Clate := 2 * HQ * weightedHeatHessConst theta
  Cmix * (tau / 2) ^ (-(1 : ℝ)) * CQ * T +
    Clate * (T ^ (theta / 2 : ℝ) / (theta / 2))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Explicit positive-time derivative bound for the faithful mild state. -/
def paper3MildMDerivPositiveTimeConstant
    (p : CM2Params) (c M T tau : ℝ) : ℝ :=
  let Cchem := paper3ChemDuhamelMDerivPositiveTimeConstant
    p c M T (1 / 4) tau
  let Cinit := heatGradientLinftyLinftyConstant *
    tau ^ (-(1 / 2) : ℝ) * M
  let CL := M * (p.a + p.b * M ^ p.α)
  let Creact := heatGradientLinftyLinftyConstant *
    (2 * Real.sqrt T) * CL
  Cinit + |p.χ₀| * Cchem + Creact
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Explicit uniform derivative bound for the faithful eliminated flux. -/
def paper3ChemFluxMDerivPositiveTimeConstant
    (p : CM2Params) (c M T tau : ℝ) : ℝ :=
  let CU := paper3MildMDerivPositiveTimeConstant p c M T tau
  let G0 := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let L0 := Chemotaxis.IntervalResolverWeakBounds.resolverWeakLapBound p M
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  (Lm * CU) * G0 + A * L0 + A * G0 * p.β * G0
end
end Chemotaxis.Paper3
end


