-- Prove2me | Definitions.hex_de.hex_4f.Def_Chemotaxis_Paper2_IntervalGradientCoeffDuhamel
-- name    : Chemotaxis_Paper2_IntervalGradientCoeffDuhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:49:58.505655+00:00
-- url     : https://prove2.me/theorems/de4fb210-af11-52fa-a875-5ee7a5646fc4
-- title:
--   Cosine diagonalization of the unit-diffusivity Neumann heat operator
-- statement:
--   Let $c_k(f)$ denote the $k$th Neumann cosine coefficient on $[0,1]$ and let $\lambda_k=(k\pi)^2$. If the coefficients of $f$ are bounded uniformly in $k$, then for every $t>0$ and $k\in\mathbb N$ the full heat operator with diffusion coefficient one satisfies
--   $$
--   c_k(S(t)f)=e^{-t\lambda_k}c_k(f).
--   $$
--   The formula includes the constant mode $k=0$.
--
--   The identity expresses the action of the heat operator as multiplication by a scalar on each cosine mode.
-- source:
--   Chemotaxis/Paper2/IntervalGradientCoeffDuhamel.lean, lines 86-109, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_48.hex_af.Def_Chemotaxis_PDE_Interval_IntervalSemigroupComposition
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
open Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.IntervalSemigroupComposition (cosineCoeffs_unitIntervalCosineHeatValue)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalDuhamelClosedC2 (duhamelSpectralCoeff DuhamelSourceTimeC1)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
noncomputable section
namespace Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
local notation "λ_" n => unitIntervalCosineEigenvalue n
/-- **(a) Heat diagonalization on cosine modes.**  For `t > 0` and ℓ∞-bounded
cosine coefficients of `f`, the cosine coefficient of the heat-propagated `S(t) f`
is the diagonal multiplier `e^{−t λ_k}` times the coefficient of `f`:

    cosineCoeffs (intervalFullSemigroupOperator t f) k
      = e^{−t λ_k} · cosineCoeffs f k.

The diffusion constant is `d = 1` (the value baked into
`intervalFullSemigroupOperator`).  Composition of the spectral kernel identity
`intervalFullSemigroupOperator_eq_cosineHeatValue_Icc` (the propagator equals the
cosine heat value on `[0,1]`, which is all `cosineCoeffs` sees) with the
coefficient extraction `cosineCoeffs_unitIntervalCosineHeatValue`. -/
theorem cosineCoeffs_intervalFullSemigroupOperator_diag
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ k, |cosineCoeffs f k| ≤ M) (k : ℕ) :
    cosineCoeffs (fun x => intervalFullSemigroupOperator t f x) k
      = Real.exp (-t * (λ_ k)) * cosineCoeffs f k := by
  -- `cosineCoeffs` only sees `[0,1]`, where the propagator equals the heat value.
  have heq : Set.EqOn (fun x => intervalFullSemigroupOperator t f x)
      (fun x => unitIntervalCosineHeatValue t (cosineCoeffs f) x)
      (Set.Icc (0 : ℝ) 1) := fun x hx =>
    intervalFullSemigroupOperator_eq_cosineHeatValue_Icc ht hf hM hx
  rw [cosineCoeffs_congr_on_Icc heq k]
  exact cosineCoeffs_unitIntervalCosineHeatValue ht hM k
end Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
end
end


