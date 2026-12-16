-- Prove2me | Definitions.hex_48.hex_23.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap
-- name    : Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:10.386631+00:00
-- url     : https://prove2.me/theorems/482365b8-ddf9-5839-8a85-d63edec87d7f
-- title:
--   Higher moment exponent and damping remainder from a lower moment
-- statement:
--   For a fixed uniform lower moment bound $C_0$ at exponent $p_0$, the collection introduces a parameter-dependent damping remainder at target exponent $P$. Its definition uses the gap $P-1-\varepsilon_{\mathrm{cross}}$, the gradient factor $P^2/4$, and the cross-term coefficient $K_{\mathrm{cross}}+1$. The interpolation parameter is
--   $$
--   \varepsilon_{\mathrm{int}}=\frac{P-1-\varepsilon_{\mathrm{cross}}}{2(K_{\mathrm{cross}}+1)(P^2/4)}.
--   $$
--   The interpolation constant uses $\max\{C_0,0\}$. The remaining terms of the damping remainder are not fully visible. The second definition selects the target exponent $\max\{p_0,\,\max\{2,m,\gamma\}+1\}+1$.
--
--   Their role is to choose a moment above both the lower moment exponent and the endpoint threshold, and to record the damping remainder associated with that choice.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalBootstrap.lean, lines 462-630, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
import Definitions.hex_12.hex_83.Def_Chemotaxis_Paper2_IntervalDomainTheorem13LogisticPowerBounds
import Definitions.hex_e4.hex_3d.Def_Chemotaxis_Paper2_IntervalDomainTheorem13StrictBoundedness
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
/-- Parameter-only target damping remainder after fixing a uniform low seed. -/
def criticalTargetDampingConstant
    (p : CM2Params) (p0 P epsCross Kcross C0 : ℝ) : ℝ :=
  let gap : ℝ := P - 1 - epsCross
  let cGrad : ℝ := P ^ 2 / 4
  let K : ℝ := Kcross + 1
  let epsInterp : ℝ := gap / (2 * K * cGrad)
  let Ceps : ℝ := scalarSeedAgmonAbsorbConstant
    (max C0 0) P p0 p.α epsInterp
  let K0 : ℝ := integralRpowAbsorbConstant P (P + p.α) (p.a + 1) 1
  max 0 (K * Ceps + K0)
/-- A target power above both the low seed and every restarted-endpoint
threshold. -/
def criticalEndpointExponent (p : CM2Params) (p0 : ℝ) : ℝ :=
  max (strictEndpointExponent p) p0 + 1
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
end
end


