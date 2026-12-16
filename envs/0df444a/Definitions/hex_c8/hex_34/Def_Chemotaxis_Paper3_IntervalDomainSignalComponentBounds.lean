-- Prove2me | Definitions.hex_c8.hex_34.Def_Chemotaxis_Paper3_IntervalDomainSignalComponentBounds
-- name    : Chemotaxis_Paper3_IntervalDomainSignalComponentBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:50:17.487575+00:00
-- url     : https://prove2.me/theorems/c834624c-9dd3-5ca1-acc2-e6045dd6e8d2
-- title:
--   Cosine coefficients and resolved linear and quadratic signals
-- statement:
--   These definitions assign real cosine coefficients to the linear elliptic source $f_{\mathrm{lin}}$ and the quadratic remainder source $f_{\mathrm{rem}}$ on the unit interval, and introduce the resolved value and gradient of each source through the Neumann resolver. Writing $\widehat f_k$ for the $k$th cosine coefficient, the two coefficient sequences are
--   $$
--   a_k=\widehat{(f_{\mathrm{lin}})}_k,\qquad b_k=\widehat{(f_{\mathrm{rem}})}_k,\qquad k\in\mathbb N.
--   $$
--   An auxiliary result gives square summability of $(a_k)$ when the density perturbation belongs to $L^2$ for the interval measure and the linear source is almost everywhere strongly measurable for that measure.
--
--   The definitions separate the two signal contributions at the coefficient, value, and gradient levels. The auxiliary result supplies the square-summability input for the linear source from $L^2$ control of the density perturbation.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSignalComponentBounds.lean, lines 18-79, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_24.hex_47.Def_Chemotaxis_Paper3_IntervalDomainEllipticRemainderCoeffs
import Definitions.hex_6d.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainResolvedSourceBounds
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
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
/-- Real linear elliptic source coefficient. -/
def paper3LinearEllipticSourceCoeffReal
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (paper3IntervalEllipticLinearProfile p uStar u) k
/-- Real quadratic elliptic source coefficient. -/
def paper3QuadraticEllipticSourceCoeffReal
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (paper3IntervalEllipticRemainderProfile p uStar u) k
def paper3LinearSignalValue
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceValue p
    (paper3LinearEllipticSourceCoeffReal p uStar u) x
def paper3LinearSignalGradient
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceGradient p
    (paper3LinearEllipticSourceCoeffReal p uStar u) x
def paper3QuadraticSignalValue
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceValue p
    (paper3QuadraticEllipticSourceCoeffReal p uStar u) x
def paper3QuadraticSignalGradient
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceGradient p
    (paper3QuadraticEllipticSourceCoeffReal p uStar u) x
/-- Linear source coefficients are `O(L2(phi))`. -/
theorem paper3LinearEllipticSourceCoeffReal_l2
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (hphi : MemLp (paper3IntervalPerturbationProfile uStar u) 2
      (intervalMeasure 1))
    (hlin_meas : AEStronglyMeasurable
      (paper3IntervalEllipticLinearProfile p uStar u)
      (intervalMeasure 1)) :
    Summable (fun k =>
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2) ∧
    Real.sqrt (∑' k,
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2) ≤
      2 * |p.ν * paper3PowerDeriv p.γ uStar| *
        Real.sqrt (∫ x in (0 : ℝ)..1,
          (paper3IntervalPerturbationProfile uStar u x) ^ 2) := by
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalEllipticLinearProfile p uStar u x| ≤
        |p.ν * paper3PowerDeriv p.γ uStar| *
          |paper3IntervalPerturbationProfile uStar u x| := by
    intro x _
    simp [paper3IntervalEllipticLinearProfile, abs_mul, mul_assoc]
  simpa [paper3LinearEllipticSourceCoeffReal] using
    (cosineCoeffs_l2_norm_le_of_pointwise_mul
      (B := |p.ν * paper3PowerDeriv p.γ uStar|)
      (abs_nonneg _) hphi hlin_meas hpoint)
end
end Chemotaxis.Paper3
end


