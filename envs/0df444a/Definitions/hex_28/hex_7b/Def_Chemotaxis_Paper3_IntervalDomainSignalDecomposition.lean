-- Prove2me | Definitions.hex_28.hex_7b.Def_Chemotaxis_Paper3_IntervalDomainSignalDecomposition
-- name    : Chemotaxis_Paper3_IntervalDomainSignalDecomposition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:58:28.755993+00:00
-- url     : https://prove2.me/theorems/287b4237-b55c-5a3a-b0cd-ba86d2a3a9a9
-- title:
--   Decomposition of the resolved signal gradient
-- statement:
--   The auxiliary coefficient identities state that, at every cosine mode $k\in\mathbb N$, the real parts of the resolved linear and remainder coefficients equal the corresponding real source coefficients multiplied by the Neumann resolver weight. For the linear and remainder profiles integrable on $[0,1]$ and under the accompanying series hypotheses, the differentiated series give the exact decomposition
--   $$
--   \partial_x(w-w_*)=\partial_x w_{\mathrm{lin}}+\partial_x w_{\mathrm{rem}},
--   $$
--   where $w-w_*$ is the resolved signal perturbation and the terms on the right are the resolved linear and remainder gradients.
--
--   The coefficient identities connect the source split to the resolved series. The gradient identity separates the two contributions to the physical signal perturbation without introducing an approximation.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSignalDecomposition.lean, lines 24-149, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_15.hex_69.Def_Chemotaxis_Paper2_IntervalResolverWeakBounds
import Definitions.hex_c8.hex_34.Def_Chemotaxis_Paper3_IntervalDomainSignalComponentBounds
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
open MeasureTheory Real
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
lemma paper3IntervalEllipticLinearResolvedCoeff_re_eq
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) :
    (paper3IntervalEllipticLinearResolvedCoeff p uStar u k).re =
      paper3LinearEllipticSourceCoeffReal p uStar u k *
        intervalNeumannResolverWeight p k := by
  simp only [paper3IntervalEllipticLinearResolvedCoeff,
    shiftedNeumannResolventCoeff,
    paper3IntervalEllipticLinearSourceCoeff,
    paper3LinearEllipticSourceCoeffReal,
    intervalNeumannResolverWeight]
  have heq :
      (((p.μ : ℂ) + (shiftedNeumannEigenvalue 0 k : ℂ))⁻¹ *
          (cosineCoeffs
            (paper3IntervalEllipticLinearProfile p uStar u) k : ℂ)) =
        (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k)⁻¹ *
          cosineCoeffs
            (paper3IntervalEllipticLinearProfile p uStar u) k : ℝ) : ℂ) := by
    simp only [shiftedNeumannEigenvalue, add_zero, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_mul]
  rw [heq, Complex.ofReal_re]
  ring
lemma paper3IntervalEllipticRemainderResolvedCoeff_re_eq
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) :
    (paper3IntervalEllipticRemainderResolvedCoeff p uStar u k).re =
      paper3QuadraticEllipticSourceCoeffReal p uStar u k *
        intervalNeumannResolverWeight p k := by
  simp only [paper3IntervalEllipticRemainderResolvedCoeff,
    shiftedNeumannResolventCoeff,
    paper3IntervalEllipticRemainderSourceCoeff,
    paper3QuadraticEllipticSourceCoeffReal,
    intervalNeumannResolverWeight]
  have heq :
      (((p.μ : ℂ) + (shiftedNeumannEigenvalue 0 k : ℂ))⁻¹ *
          (cosineCoeffs
            (paper3IntervalEllipticRemainderProfile p uStar u) k : ℂ)) =
        (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k)⁻¹ *
          cosineCoeffs
            (paper3IntervalEllipticRemainderProfile p uStar u) k : ℝ) : ℂ) := by
    simp only [shiftedNeumannEigenvalue, add_zero, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_mul]
  rw [heq, Complex.ofReal_re]
  ring
/-- Exact differentiated-series decomposition of the elliptic signal
perturbation. -/
theorem paper3IntervalResolver_gradient_sub_eq_signalComponents
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (hlin : IntervalIntegrable
      (paper3IntervalEllipticLinearProfile p uStar u) volume 0 1)
    (hrem : IntervalIntegrable
      (paper3IntervalEllipticRemainderProfile p uStar u) volume 0 1)
    (hsource_u : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p u k).re) ^ 2)
    (hsource_star : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (fun _ => uStar) k).re) ^ 2)
    (hsource_lin : Summable fun k : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2)
    (hsource_rem : Summable fun k : ℕ =>
      (paper3QuadraticEllipticSourceCoeffReal p uStar u k) ^ 2)
    (x : intervalDomainPoint) :
    intervalNeumannResolverRGrad p u x -
        intervalNeumannResolverRGrad p (fun _ => uStar) x =
      paper3LinearSignalGradient p uStar u x.1 +
        paper3QuadraticSignalGradient p uStar u x.1 := by
  rw [resolverRGrad_apply_eq, resolverRGrad_apply_eq]
  have hsub :=
    (resolver_sineSeries_summable_of_sourceL2 p hsource_u x.1).tsum_sub
      (resolver_sineSeries_summable_of_sourceL2 p hsource_star x.1)
  rw [← hsub]
  simp only [paper3LinearSignalGradient, paper3QuadraticSignalGradient]
  rw [← paper3ResolvedSourceGradient_add p hsource_lin hsource_rem x.1]
  unfold paper3ResolvedSourceGradient
  refine tsum_congr (fun k => ?_)
  have hsplit := intervalNeumannResolverCoeff_split
    p uStar u k hlin hrem
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  rw [hre, paper3IntervalEllipticLinearResolvedCoeff_re_eq,
    paper3IntervalEllipticRemainderResolvedCoeff_re_eq]
  simp only [intervalNeumannResolverGradWeight,
    intervalNeumannResolverWeight]
  ring
end
end Chemotaxis.Paper3
end


