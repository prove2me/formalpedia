-- Prove2me | Definitions.hex_53.hex_32.Def_Chemotaxis_Paper2_IntervalBFormMildToWeak
-- name    : Chemotaxis_Paper2_IntervalBFormMildToWeak
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:43:08.596865+00:00
-- url     : https://prove2.me/theorems/53326479-c167-501a-bc0e-9d264ce976db
-- title:
--   Fixed-lag Neumann duality for the truncated chemotactic flux
-- statement:
--   For a trajectory on $[0,1]$, let $g_s$ denote its truncated chemotactic flux at source time $s$. Write $B_\tau$ for the conjugate Neumann kernel operator and $P_\tau$ for the Neumann heat operator. For a given test $\phi$ and times $t$ and $s$, the property is the equality
--   $$
--   \int_0^1 (B_{t-s}g_s)(x)\phi(x)\,dx=-\int_0^1 g_s(y)\,\partial_y(P_{t-s}\phi)(y)\,dy.
--   $$
--
--   This equality specifies the spatial duality required at an individual lag in the Duhamel integral. It moves the spatial derivative onto the heat-evolved test and retains the negative sign.
-- source:
--   Chemotaxis/Paper2/IntervalBFormMildToWeak.lean, lines 31-43, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_48.hex_fa.Def_Chemotaxis_Paper2_IntervalBFormTruncatedSources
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- The lagwise B_N duality needed inside the Duhamel convolution. -/
def TruncatedBNDualityForTestAt (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (t s : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∫ x,
      intervalConjugateKernelOperator (t - s)
        (truncatedChemFluxLifted p (u s)) x * φ x
      ∂ intervalMeasure 1)
    =
  -(∫ y,
      truncatedChemFluxLifted p (u s) y *
        deriv (fun z : ℝ =>
          intervalFullSemigroupOperator (t - s) φ z) y
      ∂ intervalMeasure 1)
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


