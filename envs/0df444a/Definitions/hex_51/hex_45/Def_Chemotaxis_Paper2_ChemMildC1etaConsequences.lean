-- Prove2me | Definitions.hex_51.hex_45.Def_Chemotaxis_Paper2_ChemMildC1etaConsequences
-- name    : Chemotaxis_Paper2_ChemMildC1etaConsequences
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:34:06.979494+00:00
-- url     : https://prove2.me/theorems/51453951-ed22-5621-8481-1ca14484c73f
-- title:
--   Initial heat and differentiated reaction contributions
-- statement:
--   For the full Neumann heat operator $S$ on $[0,1]$, the collection defines the initial value contribution and the differentiated reaction contribution by
--   $$
--   I_t(x)=S(t)u_0(x),\qquad J_t(x)=\int_0^t \partial_x S(t-s)L(s,\cdot)(x)\,ds.
--   $$
--   It also records the auxiliary global $\eta$-Hölder estimate for the spatial gradient of a positive-time heat value with bounded measurable data, for $0<\eta<1$. With a data bound $C_f$ and heat time $\delta>0$, the Hölder constant is $2^{1-\eta}C_2^\eta C_\nabla^{1-\eta}\delta^{-(1+\eta)/2}C_f$, where $C_\nabla$ and $C_2$ are the gradient and second-derivative smoothing constants.
--
--   The definitions isolate the initial and reaction contributions to the mild representation, while the auxiliary estimate supplies the spatial gradient modulus for their regularity estimates.
-- source:
--   Chemotaxis/Paper2/ChemMildC1etaConsequences.lean, lines 85-131, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e2.hex_98.Def_Chemotaxis_Paper2_ChemMildHolder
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
open MeasureTheory
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.Paper2 (neumannHeatGradient_Linf_to_Ctheta secondDerivSmoothingConst gradSmoothingConst)
namespace Chemotaxis.Paper2
noncomputable section
/-- The value-form initial heat leg `S(t)u₀`. -/
noncomputable def initialValueLeg (t : ℝ) (u₀ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => intervalFullSemigroupOperator t u₀ x
/-- The differentiated reaction leg `∫₀ᵗ ∂ₓS(t-s)L(s) ds`. -/
noncomputable def reactionDerivLeg (t : ℝ) (L : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ s in (0 : ℝ)..t,
    deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (L s) z) x
/-- **Gradient-leg Hölder is committed (init/reaction legs).**  A first `x`-derivative
of a heat-semigroup value `∂ₓS(δ)f` is globally `η`-Hölder with the committed constant —
exactly the shape the bridge's `init_holder` / `react_holder` fields require.  This is
the committed global gradient smoothing `neumannHeatGradient_Linf_to_Ctheta`
(`intervalNeumannHeatSemigroup = intervalFullSemigroupOperator`), so the bridge's
gradient-leg Hölder fields are NON-VACUOUSLY realizable from a committed brick. -/
theorem gradLeg_holder_global {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1)
    {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (Chemotaxis.IntervalDomain.intervalMeasure 1))
    {Cf : ℝ} (hf : ∀ y, |f y| ≤ Cf) (x y : ℝ) :
    |deriv (fun z : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator δ f z) x
      - deriv (fun z : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator δ f z) y|
      ≤ ((2 : ℝ) ^ (1 - η) * (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η))
          * δ ^ (-((1 + η) / 2) : ℝ) * Cf) * |x - y| ^ η := by
  have h := neumannHeatGradient_Linf_to_Ctheta hδ hη0 hη1 hf_meas hf x y
  -- `intervalNeumannHeatSemigroup = intervalFullSemigroupOperator` definitionally.
  simpa using h
end
end Chemotaxis.Paper2
end


