-- Prove2me | Definitions.hex_30.hex_72.Def_Chemotaxis_Paper3_IntervalDomainPhysicalFluxRemainder
-- name    : Chemotaxis_Paper3_IntervalDomainPhysicalFluxRemainder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:00:34.108023+00:00
-- url     : https://prove2.me/theorems/3072b0da-7f85-591f-8847-80f93a4cba8a
-- title:
--   Physical Flux Remainder and Signal Gradient Decomposition
-- statement:
--   At a point $x\in[0,1]$ where $v(x)\ge0$, subtracting the eliminated linear flux from the physical chemotaxis flux gives the scalar remainder obtained after eliminating the signal. Along a classical solution on the Neumann unit interval at $0<t<T$, with constant equilibrium $(u_*,v_*)$, write $z=v-v_*$ and split its gradient as $z_x=z_{1,x}+z_{2,x}$. If $q$ is the physical sensitivity weight and $q_*$ its equilibrium value, the resulting three terms are
--   $$
--   (u-u_*)q_*z_{1,x}+u q_*z_{2,x}+u(q-q_*)z_x.
--   $$
--
--   The identities connect the physical and eliminated descriptions of the same remainder and separate the contributions from the population perturbation, the nonlinear signal response, and the change in sensitivity.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPhysicalFluxRemainder.lean, lines 13-65, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b9.hex_d5.Def_Chemotaxis_Paper3_IntervalDomainChemotaxisRemainderMode
import Definitions.hex_9b.hex_c6.Def_Chemotaxis_Paper3_IntervalDomainEliminatedNonlinearity
import Definitions.hex_7e.hex_72.Def_Chemotaxis_Paper3_IntervalDomainSolutionSignalDecomposition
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
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The physical faithful flux minus its eliminated linear part is literally
the scalar eliminated flux remainder. -/
theorem paper3ChemFluxRemainderProfileM_eq_eliminated
    (p : CM2Params) (uStar vStar : ℝ)
    (u v : intervalDomainPoint → ℝ)
    {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hv_nonneg : 0 ≤ intervalDomainLift v x) :
    paper3ChemFluxRemainderProfileM p uStar vStar u v x =
      paper3EliminatedFluxRemainder
        ((intervalDomainLift u x) ^ p.m) (uStar ^ p.m)
        (paper3SensitivityFactor p.β (intervalDomainLift v x))
        (paper3SensitivityFactor p.β vStar)
        (deriv (intervalDomainLift v) x)
        (paper3LinearSignalGradient p uStar u x) := by
  have hvbase : 0 < 1 + intervalDomainLift v x := by linarith
  unfold paper3ChemFluxRemainderProfileM
    paper3LinearChemFluxProfile intervalFluxM
    paper3EliminatedFluxRemainder paper3EliminatedFluxValue
    paper3EliminatedLinearFluxValue paper3SensitivityFactor
  rw [Real.rpow_neg hvbase.le]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Along a classical solution, the exact three-term expansion uses the
physical gradient split `grad(v-vStar)=grad Z1+grad Z2`. -/
theorem solution_paper3ChemFluxRemainderProfileM_eq_threeTerms
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t) x =
      (((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m) *
          paper3SensitivityFactor p.β vStar *
            paper3LinearSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          paper3SensitivityFactor p.β vStar *
            paper3QuadraticSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
            paper3SensitivityFactor p.β vStar) *
          deriv (intervalDomainLift (v t)) x) := by
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x := by
    simpa [intervalDomainLift, hx] using
      (hsol.v_nonneg (t := t)
        (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2)
  rw [paper3ChemFluxRemainderProfileM_eq_eliminated
    p uStar vStar (u t) (v t) hx hv_nonneg]
  apply paper3EliminatedFluxRemainder_eq
  exact solution_lift_v_deriv_eq_signalGradientComponents
    hsol ht heq Hsplit hx
end
end Chemotaxis.Paper3
end


