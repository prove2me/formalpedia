-- Prove2me | Definitions.hex_e7.hex_14.Def_Chemotaxis_Paper2_IntervalMildRegularityFromSpectrum
-- name    : Chemotaxis_Paper2_IntervalMildRegularityFromSpectrum
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:06:12.575468+00:00
-- url     : https://prove2.me/theorems/e714542a-c99a-5394-bc05-53e650f8085b
-- title:
--   Temporal regularity from local spectral representations
-- statement:
--   For the density $u$, assume agreement with a restarted cosine representation on a time neighborhood of each $t_0\in(0,T)$. For the chemical concentration $v$, assume a local spectral representation with the prescribed Neumann resolvent weights and time-$C^1$ source coefficient data. For either field $w=u$ or $w=v$, under its respective hypothesis, $t\mapsto w(t,x)$ is differentiable throughout $(0,T)$ with continuous derivative for each $x\in[0,1]$. Both $w$ and $\partial_t w$ are jointly continuous on $(0,T)\times[0,1]$. The time derivative is also jointly continuous on the open spatial slab $(0,T)\times(0,1)$.
--
--   The Neumann resolvent applied to $u(s,\cdot)$ has the auxiliary identity
--   $$
--   v(s,x)=\sum_{k\geq 0}\rho_k\,\operatorname{Re}\widehat f_k(s)\cos(k\pi x),\qquad x\in[0,1],
--   $$
--   for every time $s$, where $\rho_k$ is the resolvent weight and $\widehat f_k(s)$ is the canonical source coefficient. Its role is to supply the local spectral representation for $v$ when, for each $t_0\in(0,T)$, there exist a time-$C^1$ coefficient family and a neighborhood of $t_0$ on which that family agrees with the real parts of the canonical coefficients in every mode.
-- source:
--   Chemotaxis/Paper2/IntervalMildRegularityFromSpectrum.lean, lines 52-155, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8b.hex_94.Def_Chemotaxis_PDE_Interval_IntervalMildTimeDerivContinuity
import Definitions.hex_f2.hex_42.Def_Chemotaxis_Paper2_IntervalMildToClassical
import Definitions.hex_b7.hex_a8.Def_Chemotaxis_Paper2_IntervalResolverDirectTimeRegularity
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
open Chemotaxis.IntervalMildTimeDerivContinuity (HasTimeNeighborhoodSpectralAgreement mildSolution_hasDerivAt_time
  mildSolution_timeDeriv_continuousOn_fixed_x mildSolution_timeDeriv_jointContinuousOn)
open Chemotaxis.Paper2
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalResolverDirectTimeRegularity (HasResolverDirectSpectralData resolver_direct_differentiableAt_time
  resolver_direct_timeDeriv_continuousOn resolver_direct_jointTimeDerivInterior
  resolver_direct_jointTimeDerivClosed resolver_direct_jointSolutionClosed)
open Chemotaxis.IntervalMildToClassical (mildChemicalConcentration)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverWeight
  intervalNeumannResolverCoeff)
open Chemotaxis.IntervalResolverGradientTransfer (resolverCoeff_re_eq resolverR_apply_eq)
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.RegularityFromSpectrum
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **timeSlices (u-side)**: DifferentiableAt + continuous time derivative
for each fixed x, from `HasTimeNeighborhoodSpectralAgreement`. -/
theorem timeSlices_u_of_spectralAgreement
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (H : HasTimeNeighborhoodSpectralAgreement T u)
    (x : intervalDomainPoint) :
    (∀ t ∈ Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s => u s x) t) ∧
    ContinuousOn (fun s => deriv (fun r => u r x) s) (Ioo (0 : ℝ) T) := by
  constructor
  · intro t ht
    obtain ⟨a₀, M, hM, ha₀, a, src, offset, hτ₀, hagree⟩ :=
      H.exists_data t ht.1 ht.2
    exact (mildSolution_hasDerivAt_time hM ha₀ src hτ₀ hagree x).differentiableAt
  · exact mildSolution_timeDeriv_continuousOn_fixed_x H x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **timeSlices (v-side)**: DifferentiableAt + continuous time derivative
for the resolver v at each fixed x, from `HasResolverDirectSpectralData`. -/
theorem timeSlices_v_of_resolverSpectral
    {T : ℝ} {v : ℝ → intervalDomainPoint → ℝ} {p : CM2Params}
    (H : HasResolverDirectSpectralData T v p)
    (x : intervalDomainPoint) :
    (∀ t ∈ Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s => v s x) t) ∧
    ContinuousOn (fun s => deriv (fun r => v r x) s) (Ioo (0 : ℝ) T) := by
  constructor
  · intro t ht
    exact resolver_direct_differentiableAt_time H ht.1 ht.2 x
  · exact resolver_direct_timeDeriv_continuousOn H x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Algebraic identity**: the resolver value equals the weighted
source-coefficient cosine series.

For every time `s` and every `x : intervalDomainPoint`:
```
mildChemicalConcentration p u s x
  = ∑' k, (intervalNeumannResolverSourceCoeff p (u s) k).re
           · intervalNeumannResolverWeight p k · cos(kπ x)
```

Proof is purely algebraic:
1. `mildChemicalConcentration p u s = intervalNeumannResolverR p (u s)`
2. `resolverR_apply_eq` gives the cosine series `∑ resolverCoeff.re · cos`
3. `resolverCoeff_re_eq` rewrites each mode:
   `resolverCoeff.re = sourceCoeff.re / (μ + λ_k) = sourceCoeff.re · w_k`

No `sorry`. -/
theorem mildChemicalConcentration_eq_sourceWeight_series
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (s : ℝ)
    (x : intervalDomainPoint) :
    mildChemicalConcentration p u s x =
      ∑' k, (intervalNeumannResolverSourceCoeff p (u s) k).re *
        intervalNeumannResolverWeight p k * cosineMode k x.1 := by
  -- Unfold to `intervalNeumannResolverR p (u s) x` and apply the series identity.
  simp only [mildChemicalConcentration, resolverR_apply_eq, cosineMode]
  refine tsum_congr (fun k => ?_)
  -- Per-mode: resolverCoeff.re = sourceCoeff.re / (μ + λ_k), w_k = 1 / (μ + λ_k).
  rw [resolverCoeff_re_eq, intervalNeumannResolverWeight]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Per-`t₀` packaging theorem (clamped-witness form).**

Given, for each interior time `t₀ ∈ (0,T)`, a spectral family `aC` together with a
`DuhamelSourceTimeC1 aC` package and a time NEIGHBORHOOD `W ∈ 𝓝 t₀` on which `aC`
agrees with the canonical resolver source coefficients
`(s,k) ↦ (intervalNeumannResolverSourceCoeff p (u s) k).re`, construct
`HasResolverDirectSpectralData T (mildChemicalConcentration p u) p`.

This is the consumer-facing entry point for the soft-clamped witness: the canonical
`DuhamelSourceTimeC1` is unsatisfiable globally (the source jumps at `s = T`), but a
clamped family agreeing with it on a window around each interior `t₀` IS satisfiable,
and the per-`t₀` retyped `HasResolverDirectSpectralData` consumes exactly that.

The agreement on `𝓝 t₀` follows because the resolver value equals the canonical
weighted source series for ALL `s` (`mildChemicalConcentration_eq_sourceWeight_series`,
purely algebraic), and on `W` the clamped `aC` equals the canonical coefficient.

No `sorry`. -/
theorem hasResolverDirectSpectralData_of_clamped_perT0
    {T : ℝ} {p : CM2Params} (u : ℝ → intervalDomainPoint → ℝ)
    (H : ∀ t₀, 0 < t₀ → t₀ < T →
      ∃ (aC : ℝ → ℕ → ℝ) (_ : DuhamelSourceTimeC1 aC) (W : Set ℝ),
        W ∈ 𝓝 t₀ ∧
        (∀ s ∈ W, ∀ k, aC s k = (intervalNeumannResolverSourceCoeff p (u s) k).re)) :
    HasResolverDirectSpectralData T (mildChemicalConcentration p u) p := by
  unfold HasResolverDirectSpectralData
  intro t₀ ht₀ ht₀T
  obtain ⟨aC, src, W, hW_nhds, hW_agree⟩ := H t₀ ht₀ ht₀T
  refine ⟨aC, src, ?_⟩
  filter_upwards [hW_nhds] with s hs x
  rw [mildChemicalConcentration_eq_sourceWeight_series p u s x]
  refine tsum_congr (fun k => ?_)
  rw [hW_agree s hs k]
end Chemotaxis.Paper2.RegularityFromSpectrum
end
end


