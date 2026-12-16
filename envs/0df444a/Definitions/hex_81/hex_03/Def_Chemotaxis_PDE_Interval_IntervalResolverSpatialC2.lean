-- Prove2me | Definitions.hex_81.hex_03.Def_Chemotaxis_PDE_Interval_IntervalResolverSpatialC2
-- name    : Chemotaxis_PDE_Interval_IntervalResolverSpatialC2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:08.875538+00:00
-- url     : https://prove2.me/theorems/81030b5a-e389-588a-b30d-87f90b67a023
-- title:
--   Spatial regularity of the Neumann resolvent
-- statement:
--   Let $a_k$ and $v_k$ be the real parts of the Neumann source and resolvent coefficients on $[0,1]$, respectively, and write $\lambda_k=(k\pi)^2$. If there is a constant $C$ such that $|a_k|\le C/(k\pi)^2$ for every $k\ge1$, then $\sum_{k\ge0}\lambda_k|v_k|<\infty$. The resolvent value agrees at every point of $[0,1]$ with the real-coordinate series
--   $$
--   V(x)=\sum_{k\ge0}v_k\cos(k\pi x).
--   $$
--   Under the decay condition this series defines a $C^2$ function on $\mathbb R$ and is $C^2$ on $[0,1]$. Independently of the decay condition, the resolvent weights satisfy $\sum_{k\ge0}(\mu+\lambda_k)^{-1}<\infty$ for $\mu>0$, including the weight $1/\mu$ of the constant mode.
--
--   The eigenvalue-weighted summability supplies the spatial regularity criterion for the resolvent series. The separate weight estimate records absolute summability of the spectral resolvent multiplier without assuming decay of the source coefficients.
-- source:
--   Chemotaxis/PDE/Interval/IntervalResolverSpatialC2.lean, lines 58-163, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_85.hex_a5.Def_Chemotaxis_PDE_Interval_IntervalDuhamelClosedC2
import Definitions.hex_f1.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyInequality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverSpatialC2
noncomputable section
open Chemotaxis.PDE
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.Paper2
/-- **Eigenvalue-weighted summability of resolver coefficients.**
From `SourceCoeffQuadraticDecay`, the `(kπ)²`-weighted coefficient sum
`∑ unitIntervalCosineEigenvalue k * |(v̂_k).re|` converges.  This is the key
summability input for the `C²`-cosine-series engine. -/
theorem resolverR_summability
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) :
    Summable (fun k : ℕ =>
      unitIntervalCosineEigenvalue k * |(intervalNeumannResolverCoeff p u k).re|) := by
  have hmaj := resolverGrad2_majorant_summable_of_sourceDecay
    hdecay.C_nonneg hdecay.decay
  -- `resolverGrad2_majorant_summable_of_sourceDecay` gives
  -- `Summable (fun k => |(v̂_k).re| * (kπ)²)`.
  -- Rewrite to `unitIntervalCosineEigenvalue k * |...| = |...| * (kπ)²`.
  refine hmaj.congr (fun k => ?_)
  have hlam : unitIntervalCosineEigenvalue k = ((k : ℝ) * Real.pi) ^ 2 := by
    unfold unitIntervalCosineEigenvalue; ring
  rw [hlam, mul_comm]
/-- **Bridge: resolver value equals cosine series in `cosineMode` form.**
`intervalNeumannResolverR p u x = ∑' k, (v̂_k).re * cosineMode k x.1`,
obtained by rewriting `unitIntervalCosineMode = cosineMode`. -/
theorem resolverR_eq_cosineSeries
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p u x =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re * cosineMode k x.1 := by
  unfold intervalNeumannResolverR
  refine tsum_congr (fun k => ?_)
  rw [unitIntervalCosineMode_eq_cosineMode]
/-- **Spatial `C²` of the resolver.**  The function `x ↦ intervalNeumannResolverR p u ⟨x, hx⟩`
(the resolver value lifted to a real function on `ℝ`) is `ContDiff ℝ 2`, under
`SourceCoeffQuadraticDecay`. -/
theorem resolverR_contDiff_two
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) :
    ContDiff ℝ 2
      (fun x : ℝ => ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x) :=
  cosineCoeffSeries_contDiff_two (resolverR_summability hdecay)
/-- **Resolver weights are ℓ¹ summable**: `∑ 1/(μ+λₖ) < ∞`.

Since `wₖ = 1/(μ + (kπ)²) ~ 1/k²π²` for large `k`, this follows from
comparison with the convergent p-series `∑ 1/k²`.  For `k ≥ 1` the denominator
satisfies `μ + λₖ ≥ (kπ)²`, so `wₖ ≤ 1/(kπ)² = (1/π²)·(1/k²)`.  The `k = 0`
term `w₀ = 1/μ` is handled by restricting the comparison to `k ≥ 1` via
`summable_nat_add_iff`. -/
theorem resolverWeight_summable (p : CM2Params) :
    Summable (fun k : ℕ => intervalNeumannResolverWeight p k) := by
  -- Reduce to summability from index 1 onward (the k=0 term is a single
  -- finite value and does not affect summability).
  rw [← summable_nat_add_iff 1]
  have hlam : ∀ k : ℕ,
      unitIntervalNeumannSpectrum.eigenvalue k = (k : ℝ) ^ 2 * Real.pi ^ 2 := fun k => rfl
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- The majorant: `(1/π²) · 1/(k+1)²`, summable by the p-series `∑ 1/k²`.
  have hmaj : Summable fun k : ℕ =>
      (1 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hp2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2 this
    exact hp2.mul_left _
  refine Summable.of_nonneg_of_le
    (fun k => (intervalNeumannResolverWeight_nonneg p (k + 1)))
    ?_ hmaj
  intro k
  -- The denominator at `k+1` is positive.
  have hden_pos : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue (k + 1) :=
    intervalNeumannResolver_denom_pos p (k + 1)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- Lower bound: `μ + λ_{k+1} ≥ ((k+1)π)²`.
  have hlow : ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≤
      p.μ + unitIntervalNeumannSpectrum.eigenvalue (k + 1) := by
    rw [hlam (k + 1)]
    push_cast
    nlinarith [p.hμ.le, sq_nonneg ((k : ℝ) + 1), sq_nonneg Real.pi]
  have hbase_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
  -- Therefore `w_{k+1} = 1/(μ+λ_{k+1}) ≤ 1/((k+1)²π²) = (1/π²)·1/(k+1)²`.
  change intervalNeumannResolverWeight p (k + 1) ≤ _
  unfold intervalNeumannResolverWeight
  have hineq := one_div_le_one_div_of_le hbase_pos hlow
  have heq : 1 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2) =
      1 / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [div_mul_div_comm, one_mul, mul_comm]
  linarith
end
end Chemotaxis.IntervalResolverSpatialC2
end


