-- Prove2me | Definitions.hex_23.hex_58.Def_Chemotaxis_Paper2_IntervalResolverTimeFromJointUT
-- name    : Chemotaxis_Paper2_IntervalResolverTimeFromJointUT
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:31.477484+00:00
-- url     : https://prove2.me/theorems/23582852-a3a4-5625-bc98-6335fd236b76
-- title:
--   Joint time regularity data and the candidate Neumann resolvent derivative
-- statement:
--   The input data consist of a trajectory $u$ and a jointly continuous time derivative field $q$ on $(0,T)\times[0,1]$. The trajectory is jointly continuous there, and the pointwise time derivative relation $\partial_t u(t,x)=q(t,x)$ is required for every $t\in(0,T)$ and every $x\in[0,1]$, including both endpoints. Define the physical source $f=\nu u^\gamma$ and the chain-rule expression $g=\nu\gamma u^{\gamma-1}q$, together with their Neumann cosine coefficients $\widehat f_k$ and $\widehat g_k$. The candidate time derivative of the resolvent is
--   $$
--   \sum_{k=0}^{\infty}\frac{\widehat g_k(t)}{\mu+(k\pi)^2}\cos(k\pi x).
--   $$
--
--   These definitions specify the time regularity input and the spectral expression to be identified with the time derivative of the homogeneous Neumann resolvent. The definition of the candidate does not itself assert that identification.
-- source:
--   Chemotaxis/Paper2/IntervalResolverTimeFromJointUT.lean, lines 33-79, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_18.Def_Chemotaxis_PDE_Interval_IntervalNeumannEllipticResolverR
import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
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
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverCoeff
  intervalNeumannResolverWeight)
noncomputable section
namespace Chemotaxis.Paper2
/-- The exact input needed to pass time regularity from `u` to its elliptic
resolver.  In particular, `hasTimeDeriv` is required at the two spatial
endpoints as well as in the interior. -/
structure ResolverTimeFromJointUTData
    (T : ℝ) (u : ℝ → intervalDomainPoint → ℝ) (ut : ℝ → ℝ → ℝ) : Prop where
  jointValue :
    ContinuousOn
      (Function.uncurry (fun t x => intervalDomainLift (u t) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  jointTimeDeriv :
    ContinuousOn (Function.uncurry ut)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  positive :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < intervalDomainLift (u t) x
  hasTimeDeriv :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => intervalDomainLift (u s) x) (ut t x) t
/-- The physical power source of the elliptic equation. -/
def resolverPowerSource (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  p.ν * intervalDomainLift (u t) x ^ p.γ
/-- Its genuine chain-rule time derivative. -/
def resolverPowerSourceTimeDeriv (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (ut : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  p.ν * p.γ * intervalDomainLift (u t) x ^ (p.γ - 1) * ut t x
/-- Cosine coefficients of the physical power source. -/
def resolverPowerSourceCoeff (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (resolverPowerSource p u t) k
/-- Cosine coefficients of the physical source time derivative. -/
def resolverPowerSourceTimeDerivCoeff (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (ut : ℝ → ℝ → ℝ)
    (t : ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (resolverPowerSourceTimeDeriv p u ut t) k
/-- The candidate time derivative of the elliptic resolver. -/
def resolverTimeDerivFromJointUT (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (ut : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  ∑' k : ℕ, resolverPowerSourceTimeDerivCoeff p u ut t k *
    intervalNeumannResolverWeight p k * cosineMode k x
end Chemotaxis.Paper2
end
end


