-- Prove2me | Definitions.hex_ba.hex_b6.Def_Chemotaxis_Paper2_IntervalDomainTimeShift
-- name    : Chemotaxis_Paper2_IntervalDomainTimeShift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:16.145627+00:00
-- url     : https://prove2.me/theorems/bab6adab-867f-50db-ab5f-ebb6313fcaed
-- title:
--   Translation of interval classical regularity in time
-- statement:
--   The property requires that for every $T$ and every pair $(u,v)$ with the nine classical regularity conditions on the interval up to $T$, and for every $\tau$ satisfying $0<\tau<T$, the translated pair
--   $$
--   (u_\tau,v_\tau)(t,x)=\bigl(u(t+\tau,x),v(t+\tau,x)\bigr)
--   $$
--   satisfy the same classical regularity conditions up to $T-\tau$.
--
--   Its role is to formulate preservation of the regularity class when a positive time is taken as the new initial time, without changing the spatial domain.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTimeShift.lean, lines 19-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.TimeShift
/-- The regularity time-shift hypothesis: shifting `t ↦ t + τ` preserves
the 9 regularity conjuncts. Each conjunct is either spatial-only
(trivial) or involves time derivatives (chain rule). -/
def RegularityTimeShiftWorks : Prop :=
  ∀ {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ},
    intervalDomainClassicalRegularity T u v →
  ∀ {τ : ℝ}, 0 < τ → τ < T →
    intervalDomainClassicalRegularity (T - τ)
      (fun t x => u (t + τ) x) (fun t x => v (t + τ) x)
end Chemotaxis.Paper2.TimeShift
end
end


