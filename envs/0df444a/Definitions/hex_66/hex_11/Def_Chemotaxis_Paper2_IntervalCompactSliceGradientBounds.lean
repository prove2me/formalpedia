-- Prove2me | Definitions.hex_66.hex_11.Def_Chemotaxis_Paper2_IntervalCompactSliceGradientBounds
-- name    : Chemotaxis_Paper2_IntervalCompactSliceGradientBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:09.500966+00:00
-- url     : https://prove2.me/theorems/66114791-558e-51ad-90a9-e65965e311af
-- title:
--   Cosine derivative bounds and endpoint behavior of zero extensions
-- statement:
--   Write $\lambda_n=(n\pi)^2$ for the unit-interval Neumann eigenvalues. For any real sequence $(c_n)$, every $n\ge 0$, and every $x\in\mathbb R$, each of the terms $-c_n n\pi\sin(n\pi x)$ and $-c_n(n\pi)^2\cos(n\pi x)$ is bounded in absolute value by $\lambda_n|c_n|$. If $(E_n)$ is summable and $\lambda_n|c_n|\le E_n$ for every $n$, then for every $x\in\mathbb R$,
--   $$
--   \max\!\left\{\left|\sum_{n\ge 0} -c_n n\pi\sin(n\pi x)\right|,\left|\sum_{n\ge 0} -c_n(n\pi)^2\cos(n\pi x)\right|\right\}\le\sum_{n\ge 0}E_n.
--   $$
--   For an arbitrary interval slice at any time, its zero extension is not differentiable at either endpoint where the endpoint value is strictly positive. With the derivative assigned zero at points of nondifferentiability, the first derivative of the extension vanishes on $(-\infty,0)$ and $(1,\infty)$ and at both endpoints. The iterated derivative also vanishes at both endpoints under the same convention.
--
--   The series estimates control the two spatial derivative series by one summable envelope. The extension facts distinguish the endpoint values of the totalized derivatives from classical differentiability at the boundary.
-- source:
--   Chemotaxis/Paper2/IntervalCompactSliceGradientBounds.lean, lines 75-305, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
namespace Chemotaxis.Paper2.CompactSliceGradientBounds
local notation "λ_" n => unitIntervalCosineEigenvalue n
/-- Per-term gradient bound: `|c n·(-(nπ)·sin(nπx))| ≤ (nπ)|c n| ≤ λ_n|c n|`. -/
theorem grad_term_abs_le (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    |c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))|
      ≤ unitIntervalCosineEigenvalue n * |c n| := by
  have hterm : |c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))|
      ≤ ((n : ℝ) * Real.pi) * |c n| := by
    rw [abs_mul, abs_mul, abs_neg]
    calc |c n| * (|(n : ℝ) * Real.pi| * |Real.sin ((n : ℝ) * Real.pi * x)|)
        ≤ |c n| * (((n : ℝ) * Real.pi) * 1) := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · exact Real.abs_sin_le_one _
      _ = ((n : ℝ) * Real.pi) * |c n| := by ring
  have hle : ((n : ℝ) * Real.pi) ≤ unitIntervalCosineEigenvalue n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [unitIntervalCosineEigenvalue]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      have hnpi : (1 : ℝ) ≤ (n : ℝ) * Real.pi := by nlinarith [Real.two_le_pi, hn1]
      unfold unitIntervalCosineEigenvalue; nlinarith [hnpi]
  exact le_trans hterm (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
/-- Per-term second-derivative bound:
`|c n·(-(nπ)²·cos(nπx))| ≤ λ_n|c n|`. -/
theorem grad2_term_abs_le (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    |c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))|
      ≤ unitIntervalCosineEigenvalue n * |c n| := by
  rw [abs_mul, abs_mul, abs_neg]
  have hlam : unitIntervalCosineEigenvalue n = ((n : ℝ) * Real.pi) ^ 2 := by
    unfold unitIntervalCosineEigenvalue; ring
  rw [hlam, mul_comm]
  calc (|((n : ℝ) * Real.pi) ^ 2| * |Real.cos ((n : ℝ) * Real.pi * x)|) * |c n|
      ≤ (((n : ℝ) * Real.pi) ^ 2 * 1) * |c n| := by
        gcongr
        · rw [abs_of_nonneg (by positivity)]
        · exact Real.abs_cos_le_one _
    _ = ((n : ℝ) * Real.pi) ^ 2 * |c n| := by ring
/-- Generic gradient-series absolute bound: if `λ_n|c n|` is dominated by a
summable envelope `E`, then `|deriv (∑' cₙcos)|(x) ≤ ∑ E`. -/
theorem grad_series_abs_le (c E : ℕ → ℝ) (x : ℝ)
    (hE_summable : Summable E)
    (hcE : ∀ n, unitIntervalCosineEigenvalue n * |c n| ≤ E n) :
    |∑' n, c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))|
      ≤ ∑' n, E n := by
  have hterm : ∀ n, |c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))| ≤ E n :=
    fun n => le_trans (grad_term_abs_le c x n) (hcE n)
  have hsum_absg : Summable (fun n =>
      ‖c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))‖) :=
    hE_summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hterm n)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm hsum_absg) ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_absg hE_summable
  rw [Real.norm_eq_abs]; exact hterm n
/-- Generic second-derivative-series absolute bound. -/
theorem grad2_series_abs_le (c E : ℕ → ℝ) (x : ℝ)
    (hE_summable : Summable E)
    (hcE : ∀ n, unitIntervalCosineEigenvalue n * |c n| ≤ E n) :
    |∑' n, c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))|
      ≤ ∑' n, E n := by
  have hterm : ∀ n, |c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))| ≤ E n :=
    fun n => le_trans (grad2_term_abs_le c x n) (hcE n)
  have hsum_absg : Summable (fun n =>
      ‖c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))‖) :=
    hE_summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hterm n)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm hsum_absg) ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_absg hE_summable
  rw [Real.norm_eq_abs]; exact hterm n
/-- The lift of `u σ` is NOT differentiable at the left endpoint `0` when its
value there is strictly positive (jump from `0` on `Iio 0`). -/
theorem not_differentiableAt_lift_left (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ)
    (hval : 0 < intervalDomainLift (u σ) 0) :
    ¬ DifferentiableAt ℝ (intervalDomainLift (u σ)) 0 := by
  intro hdiff
  have hcont := hdiff.continuousAt
  have htleft : Filter.Tendsto (intervalDomainLift (u σ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlift0 : (intervalDomainLift (u σ)) =ᶠ[nhdsWithin 0 (Set.Iio 0)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp [intervalDomainLift,
      show ¬((x : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.1 (not_le.mpr hx)]
  have htleft0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
    htleft.congr' hlift0
  have heq : intervalDomainLift (u σ) 0 = 0 :=
    tendsto_nhds_unique htleft0 tendsto_const_nhds
  linarith
/-- The lift of `u σ` is NOT differentiable at the right endpoint `1` when its
value there is strictly positive (jump to `0` on `Ioi 1`). -/
theorem not_differentiableAt_lift_right (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ)
    (hval : 0 < intervalDomainLift (u σ) 1) :
    ¬ DifferentiableAt ℝ (intervalDomainLift (u σ)) 1 := by
  intro hdiff
  have hcont := hdiff.continuousAt
  have htright : Filter.Tendsto (intervalDomainLift (u σ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlift0 : (intervalDomainLift (u σ)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : (1 : ℝ) < x)
    simp [intervalDomainLift,
      show ¬((x : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.2 (not_le.mpr hx)]
  have htright0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
    htright.congr' hlift0
  have heq : intervalDomainLift (u σ) 1 = 0 :=
    tendsto_nhds_unique htright0 tendsto_const_nhds
  linarith
/-- `deriv (lift (u σ))` is identically `0` on `Iio 0` (lift `≡ 0` there). -/
theorem deriv_lift_eq_zero_on_Iio (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    Set.EqOn (deriv (intervalDomainLift (u σ))) (fun _ => 0) (Set.Iio 0) := by
  intro y hy
  have hloc : intervalDomainLift (u σ) =ᶠ[nhds y] (fun _ => 0) := by
    have hmem : Set.Iio (0:ℝ) ∈ nhds y := isOpen_Iio.mem_nhds hy
    filter_upwards [hmem] with z (hz : z < 0)
    simp [intervalDomainLift,
      show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.1 (not_le.mpr hz)]
  rw [hloc.deriv_eq]; simp
/-- `deriv (lift (u σ))` is identically `0` on `Ioi 1`. -/
theorem deriv_lift_eq_zero_on_Ioi (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    Set.EqOn (deriv (intervalDomainLift (u σ))) (fun _ => 0) (Set.Ioi 1) := by
  intro y hy
  have hloc : intervalDomainLift (u σ) =ᶠ[nhds y] (fun _ => 0) := by
    have hmem : Set.Ioi (1:ℝ) ∈ nhds y := isOpen_Ioi.mem_nhds hy
    filter_upwards [hmem] with z (hz : (1:ℝ) < z)
    simp [intervalDomainLift,
      show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.2 (not_le.mpr hz)]
  rw [hloc.deriv_eq]; simp
/-- `deriv (lift (u σ)) 0 = 0` unconditionally: if not differentiable at `0` it
is junk `0`; otherwise the left-derivative (from `Iio 0` where lift `≡ 0`) forces
the derivative to be `0` (`UniqueDiffWithinAt.eq_deriv` on `Iio 0`). -/
theorem deriv_lift_eq_zero_at_left (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (intervalDomainLift (u σ)) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (intervalDomainLift (u σ)) 0
  · have hwithin : HasDerivWithinAt (intervalDomainLift (u σ))
        (deriv (intervalDomainLift (u σ)) 0) (Set.Iio 0) 0 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : intervalDomainLift (u σ) =ᶠ[nhdsWithin 0 (Set.Iio 0)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
      simp [intervalDomainLift,
        show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.1 (not_le.mpr hz)]
    -- lift 0 = 0 (continuity from the left, lift ≡ 0 there).
    have hpt : intervalDomainLift (u σ) 0 = 0 := by
      have hcont := hd.continuousAt
      have htleft : Filter.Tendsto (intervalDomainLift (u σ))
          (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htleft0 : Filter.Tendsto (fun _ : ℝ => (0:ℝ))
          (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
        htleft.congr' hcong
      exact tendsto_nhds_unique htleft0 tendsto_const_nhds
    have hconst : HasDerivWithinAt (intervalDomainLift (u σ)) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Set.Iio 0) (0:ℝ)).congr_of_eventuallyEq hcong hpt
    exact UniqueDiffWithinAt.eq_deriv (Set.Iio 0) (uniqueDiffWithinAt_Iio 0) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd
/-- `deriv (lift (u σ)) 1 = 0` unconditionally. -/
theorem deriv_lift_eq_zero_at_right (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (intervalDomainLift (u σ)) 1 = 0 := by
  by_cases hd : DifferentiableAt ℝ (intervalDomainLift (u σ)) 1
  · have hwithin : HasDerivWithinAt (intervalDomainLift (u σ))
        (deriv (intervalDomainLift (u σ)) 1) (Set.Ioi 1) 1 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : intervalDomainLift (u σ) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : (1:ℝ) < z)
      simp [intervalDomainLift,
        show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.2 (not_le.mpr hz)]
    have hpt : intervalDomainLift (u σ) 1 = 0 := by
      have hcont := hd.continuousAt
      have htright : Filter.Tendsto (intervalDomainLift (u σ))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htright0 : Filter.Tendsto (fun _ : ℝ => (0:ℝ))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
        htright.congr' hcong
      exact tendsto_nhds_unique htright0 tendsto_const_nhds
    have hconst : HasDerivWithinAt (intervalDomainLift (u σ)) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1:ℝ) (Set.Ioi 1) (0:ℝ)).congr_of_eventuallyEq hcong hpt
    exact UniqueDiffWithinAt.eq_deriv (Set.Ioi 1) (uniqueDiffWithinAt_Ioi 1) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd
/-- **Second derivative of the lift vanishes at the left endpoint `0`.**
`deriv(lift)` is `0` both AT `0` and on `Iio 0`, so locally `0` to the left;
either not differentiable at `0` (junk `0`) or matched against the const-`0`
left-derivative. -/
theorem deriv2_lift_eq_zero_left (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (deriv (intervalDomainLift (u σ))) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (deriv (intervalDomainLift (u σ))) 0
  · have hwithin : HasDerivWithinAt (deriv (intervalDomainLift (u σ)))
        (deriv (deriv (intervalDomainLift (u σ))) 0) (Set.Iio 0) 0 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : deriv (intervalDomainLift (u σ))
        =ᶠ[nhdsWithin 0 (Set.Iio 0)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact deriv_lift_eq_zero_on_Iio u σ hy
    have hconst : HasDerivWithinAt (deriv (intervalDomainLift (u σ))) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Set.Iio 0) (0:ℝ)).congr_of_eventuallyEq hcong
        (deriv_lift_eq_zero_at_left u σ)
    exact UniqueDiffWithinAt.eq_deriv (Set.Iio 0) (uniqueDiffWithinAt_Iio 0) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd
/-- **Second derivative of the lift vanishes at the right endpoint `1`.** -/
theorem deriv2_lift_eq_zero_right (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (deriv (intervalDomainLift (u σ))) 1 = 0 := by
  by_cases hd : DifferentiableAt ℝ (deriv (intervalDomainLift (u σ))) 1
  · have hwithin : HasDerivWithinAt (deriv (intervalDomainLift (u σ)))
        (deriv (deriv (intervalDomainLift (u σ))) 1) (Set.Ioi 1) 1 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : deriv (intervalDomainLift (u σ))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact deriv_lift_eq_zero_on_Ioi u σ hy
    have hconst : HasDerivWithinAt (deriv (intervalDomainLift (u σ))) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1:ℝ) (Set.Ioi 1) (0:ℝ)).congr_of_eventuallyEq hcong
        (deriv_lift_eq_zero_at_right u σ)
    exact UniqueDiffWithinAt.eq_deriv (Set.Ioi 1) (uniqueDiffWithinAt_Ioi 1) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd
end Chemotaxis.Paper2.CompactSliceGradientBounds
end


