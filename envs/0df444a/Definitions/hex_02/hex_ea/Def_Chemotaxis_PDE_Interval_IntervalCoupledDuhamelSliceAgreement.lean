-- Prove2me | Definitions.hex_02.hex_ea.Def_Chemotaxis_PDE_Interval_IntervalCoupledDuhamelSliceAgreement
-- name    : Chemotaxis_PDE_Interval_IntervalCoupledDuhamelSliceAgreement
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:08.232286+00:00
-- url     : https://prove2.me/theorems/02ea02f4-9085-53bb-a40a-bc99b1772256
-- title:
--   Endpoint Cancellation of the Chemotaxis Flux
-- statement:
--   For every parameter choice and every density slice $w$ on $[0,1]$, the gradient-form chemotaxis flux $J_w$ constructed from the Neumann elliptic resolver vanishes at both endpoints.
--
--   $$
--   J_w(0)=0,\qquad J_w(1)=0
--   $$
--
--   These auxiliary identities express the homogeneous boundary flux inherited from the vanishing endpoint gradient of the resolved signal.
-- source:
--   Chemotaxis/PDE/Interval/IntervalCoupledDuhamelSliceAgreement.lean, lines 23-39, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
import Definitions.hex_63.hex_d3.Def_Chemotaxis_Paper2_IntervalGradientDuhamelMap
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
/-- The Picard gradient-form chemotaxis flux vanishes at the left endpoint.
This is the endpoint cancellation requested for the `Q` factor: the endpoint
resolver gradient is zero. -/
theorem chemFluxLifted_endpoint_zero
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    chemFluxLifted p w 0 = 0 := by
  unfold chemFluxLifted
  rw [Chemotaxis.Paper2.resolverGradReal_zero]
  simp
/-- The Picard gradient-form chemotaxis flux vanishes at the right endpoint. -/
theorem chemFluxLifted_endpoint_one
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    chemFluxLifted p w 1 = 0 := by
  unfold chemFluxLifted
  rw [Chemotaxis.Paper2.resolverGradReal_one]
  simp
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end


