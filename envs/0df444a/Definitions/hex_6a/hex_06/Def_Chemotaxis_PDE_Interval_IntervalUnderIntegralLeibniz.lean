-- Prove2me | Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
-- name    : Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:26.824484+00:00
-- url     : https://prove2.me/theorems/6a06414d-4ecb-51bd-8bf9-58b90c577427
-- title:
--   Differentiation in time under the integral over the unit interval
-- statement:
--   Let $\mu$ denote Lebesgue measure on $\mathbb R$ restricted to the open interval $(0,1)$. For functions $g,g':\mathbb R\times\mathbb R\to\mathbb R$ of time $s$ and space $y$, the ball $B(\tau,\delta)$ is the open interval $(\tau-\delta,\tau+\delta)$. No new objects are defined in this bundle. Two auxiliary statements are given.
--
--   Time differentiation of the interval integral. Let $\tau$ be real and $\delta>0$. Assume the following. The function $g(s,\cdot)$ is almost everywhere strongly measurable for $\mu$ for all $s$ in some neighborhood of $\tau$. The function $g(\tau,\cdot)$ is interval integrable on $[0,1]$. The function $g'(\tau,\cdot)$ is almost everywhere strongly measurable for $\mu$. There is a function $b:\mathbb R\to\mathbb R$ integrable for $\mu$ such that for $\mu$-almost every $y$ and every $s\in B(\tau,\delta)$ one has $|g'(s,y)|\le b(y)$. For $\mu$-almost every $y$ and every $s\in B(\tau,\delta)$ the map $r\mapsto g(r,y)$ is differentiable at $s$ with derivative $g'(s,y)$. Then the map $s\mapsto\int_0^1 g(s,y)\,dy$ is differentiable at $\tau$ and
--   $$
--   \frac{d}{ds}\int_0^1 g(s,y)\,dy\Big|_{s=\tau}=\int_0^1 g'(\tau,y)\,dy .
--   $$
--   The quantifier order matters. The exceptional null set of $y$ is chosen first and then the bound and the differentiability hold for all $s$ in the ball simultaneously.
--
--   Existence of an integrable envelope. Let $\tau$ be real and $\delta>0$. If $(s,y)\mapsto g'(s,y)$ is continuous on the compact rectangle $[\tau-\delta,\tau+\delta]\times[0,1]$, then there is a function $b:\mathbb R\to\mathbb R$ integrable for $\mu$ such that for $\mu$-almost every $y$ and every $s\in B(\tau,\delta)$ one has $|g'(s,y)|\le b(y)$.
--
--   The first statement is the Leibniz rule for time differentiation of the integral over the unit interval with a locally uniform integrable dominating function. It is conditional on all the listed hypotheses. The second statement produces a dominating function of the kind required in the first from joint continuity of $g'$ on a closed slab around $\tau$.
-- source:
--   Chemotaxis/PDE/Interval/IntervalUnderIntegralLeibniz.lean, lines 57-182, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_58.hex_d9.Def_Chemotaxis_Paper2_IntervalDomainLpMonotonicity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
/-- **Localized under-integral time-Leibniz on `[0,1]`.**

For a family `g : ℝ → ℝ → ℝ` (time `τ`, space `x`) with

* (D1) per-`x` time differentiability on the whole ball `Metric.ball τ δ`
       (`h_diff`), with derivative `g'`;
* (D2) a single integrable envelope `bound` dominating `‖g' s y‖` for *all*
       `s ∈ Metric.ball τ δ` (`h_bound`, `hbound_int`);
* the usual measurability/integrability side conditions at the base point,

we get the genuine derivative of the spatial integral

    `d/dτ ∫₀¹ g τ x dx = ∫₀¹ g' τ x dx`.

The radius `δ` is *arbitrary positive*; the caller will pick `δ` small enough
that `Metric.ball τ δ ⊆ Ioo 0 T`, so that (D1) follows pointwise from the
interior-time-differentiability conjunct of `intervalDomainClassicalRegularity`.

This is just a thin renaming of
`intervalDomain_intervalIntegral_hasDerivAt_of_dominated_deriv_le` with the
ball radius made an explicit positive parameter `δ` (the original hard-codes
`δ = 1`).  The localization is what lets the caller stay inside `(0,T)`. -/
theorem intervalIntegral_hasDerivAt_time_of_local
    {g g' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {τ δ : ℝ} (hδ : 0 < δ)
    (hF_meas :
      ∀ᶠ s in 𝓝 τ,
        AEStronglyMeasurable (g s) intervalDomainInteriorMeasure)
    (hF_int : IntervalIntegrable (g τ) volume 0 1)
    (hF'_meas :
      AEStronglyMeasurable (g' τ) intervalDomainInteriorMeasure)
    (h_bound :
      ∀ᵐ y ∂intervalDomainInteriorMeasure,
        ∀ s ∈ Metric.ball τ δ, ‖g' s y‖ ≤ bound y)
    (hbound_int : Integrable bound intervalDomainInteriorMeasure)
    (h_diff :
      ∀ᵐ y ∂intervalDomainInteriorMeasure,
        ∀ s ∈ Metric.ball τ δ, HasDerivAt (fun r => g r y) (g' s y) s) :
    HasDerivAt
      (fun s => ∫ y in (0 : ℝ)..1, g s y)
      (∫ y in (0 : ℝ)..1, g' τ y) τ := by
  -- Reduce to the finite-measure parametric-integral theorem on the interior
  -- measure (volume restricted to `Ioo 0 1`), exactly as in the `δ = 1`
  -- helper, but with `δ` an explicit positive radius.
  have hF_int_restrict :
      Integrable (g τ) intervalDomainInteriorMeasure := by
    have hIoc : Integrable
        (g τ) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (show (0 : ℝ) ≤ 1 by norm_num)).mp hF_int).integrable
    simpa [intervalDomainInteriorMeasure,
      MeasureTheory.restrict_Ioo_eq_restrict_Ioc] using hIoc
  have hmain :
      HasDerivAt
        (fun s => ∫ y, g s y ∂intervalDomainInteriorMeasure)
        (∫ y, g' τ y ∂intervalDomainInteriorMeasure) τ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := intervalDomainInteriorMeasure)
      (bound := bound)
      (F := g)
      (F' := g')
      (x₀ := τ)
      (s := Metric.ball τ δ)
      (Metric.ball_mem_nhds τ hδ)
      hF_meas hF_int_restrict hF'_meas h_bound hbound_int h_diff).2
  simpa [intervalDomainInteriorMeasure,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc] using hmain
/-- **The (D2) envelope, from joint continuity of `∂ₜg` on a compact slab.**

Given the time-derivative field `g'` *jointly continuous* on the compact slab
`Set.Icc (τ−δ) (τ+δ) ×ˢ Set.Icc 0 1`, there is a single **constant** integrable
envelope `bound ≡ M` with `‖g' s y‖ ≤ bound y` for every `s ∈ Metric.ball τ δ`
and almost every `y` (the interior measure is supported in `Ioo 0 1 ⊆ Icc 0 1`).
A constant is `intervalDomainInteriorMeasure`-integrable because that measure is
finite (`volume.restrict (Ioo 0 1)`, total mass `1`).

This is the reusable lemma that supplies the `h_bound`/`hbound_int` hypotheses of
`intervalIntegral_hasDerivAt_time_of_local`: joint continuity on the compact
slab is exactly the genuine `C¹`-in-time (continuous `∂ₜu`) regularity that the
strengthened time conjunct of `intervalDomainClassicalRegularity` records. -/
theorem exists_bound_of_continuousOn_slab
    {g' : ℝ → ℝ → ℝ} {τ δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (Function.uncurry g')
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ bound : ℝ → ℝ,
      Integrable bound intervalDomainInteriorMeasure ∧
      (∀ᵐ y ∂intervalDomainInteriorMeasure,
        ∀ s ∈ Metric.ball τ δ, ‖g' s y‖ ≤ bound y) := by
  have _ := hδ
  classical
  -- The slab is compact, so the continuous `‖∂ₜg‖` attains a finite bound `M`.
  have hcompact : IsCompact
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨fun _ => M, ?_, ?_⟩
  · -- A constant is integrable for the finite interior measure.
    have : IsFiniteMeasure intervalDomainInteriorMeasure := by
      refine ⟨?_⟩
      simp [intervalDomainInteriorMeasure, MeasureTheory.Measure.restrict_apply,
        Real.volume_Ioo]
    exact integrable_const M
  · -- Almost every `y` lies in `Ioo 0 1 ⊆ Icc 0 1`; for `s ∈ ball τ δ ⊆
    -- Icc (τ−δ) (τ+δ)` the slab bound `M` applies.
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    refine Filter.Eventually.of_forall (fun y hy s hs => ?_)
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    have hsIcc : s ∈ Set.Icc (τ - δ) (τ + δ) := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [Set.mem_Icc]
      constructor <;> [linarith [abs_lt.mp hs |>.1]; linarith [abs_lt.mp hs |>.2]]
    exact hM (s, y) (Set.mk_mem_prod hsIcc hyIcc)
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end


