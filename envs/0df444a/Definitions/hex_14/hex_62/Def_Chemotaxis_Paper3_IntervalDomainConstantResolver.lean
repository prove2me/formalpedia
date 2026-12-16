-- Prove2me | Definitions.hex_14.hex_62.Def_Chemotaxis_Paper3_IntervalDomainConstantResolver
-- name    : Chemotaxis_Paper3_IntervalDomainConstantResolver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:20:31.710193+00:00
-- url     : https://prove2.me/theorems/146209a5-f58e-57e2-a201-cd17a6db0c6f
-- title:
--   Neumann resolvent gradient for a constant population
-- statement:
--   For a constant population $u_*$ on $[0,1]$, the real part of the $k$th Neumann resolvent source coefficient is the $k$th cosine coefficient of the constant function $\nu u_*^\gamma$ for every $k\in\mathbb N$. With $R$ denoting the Neumann elliptic resolvent acting on the signal source, the reconstructed spatial gradient satisfies
--   $$
--   \partial_x R(\nu u_*^\gamma)(x)=0,\qquad x\in[0,1].
--   $$
--
--   The coefficient identity and the gradient statement identify the constant population as producing no spatial signal gradient through the Neumann resolvent.
-- source:
--   Chemotaxis/Paper3/IntervalDomainConstantResolver.lean, lines 17-78, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainResolverStrictPos
import Definitions.hex_24.hex_47.Def_Chemotaxis_Paper3_IntervalDomainEllipticRemainderCoeffs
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
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
lemma intervalNeumannResolverSourceCoeff_const_re
    (p : CM2Params) (uStar : ℝ) (k : ℕ) :
    (intervalNeumannResolverSourceCoeff p (fun _ => uStar) k).re =
      cosineCoeffs (fun _ : ℝ => p.ν * uStar ^ p.γ) k := by
  change cosineCoeffs
      (fun x => p.ν * intervalDomainLift
        (fun _ : intervalDomainPoint => uStar) x ^ p.γ) k = _
  exact paper3_cosineCoeffs_congr_on_Icc
    (fun x hx => by simp [intervalDomainLift, hx]) k
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The gradient reconstruction of a constant source is identically zero. -/
theorem intervalNeumannResolverRGrad_const
    (p : CM2Params) (uStar : ℝ) (x : intervalDomainPoint) :
    intervalNeumannResolverRGrad p (fun _ => uStar) x = 0 := by
  rw [resolverRGrad_apply_eq]
  have hzero :
      (fun k : ℕ =>
        (intervalNeumannResolverCoeff p (fun _ => uStar) k).re *
          (-((k : ℝ) * Real.pi) *
            Real.sin ((k : ℝ) * Real.pi * x.1))) = fun _ => 0 := by
    funext k
    rw [resolverCoeff_re_eq,
      intervalNeumannResolverSourceCoeff_const_re,
      cosineCoeffs_const]
    by_cases hk : k = 0
    · subst k
      simp
    · simp [hk]
  rw [hzero, tsum_zero]
end
end Chemotaxis.Paper3
end


