-- Prove2me | Definitions.hex_2b.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainL2EnergyInequality
-- name    : Chemotaxis_Paper2_IntervalDomainL2EnergyInequality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:16.966717+00:00
-- url     : https://prove2.me/theorems/2beb84d8-961c-5811-ab2d-d074f7a195be
-- title:
--   Pointwise time derivatives of a solution difference and its square
-- statement:
--   For a classical solution on the unit interval with horizon $T$, the time derivative specified by the equation is a genuine derivative of $s\mapsto u(s,x)$ at every $0<t<T$ and $x\in(0,1)$. For two classical solutions with the same parameters and horizons $T_1$ and $T_2$, set $w=u_1-u_2$. At each $x\in(0,1)$ and $0<t<\min(T_1,T_2)$, the time slices of $w$ and $w^2$ are differentiable and satisfy
--   $$
--   \begin{aligned}
--   \partial_t w(t,x)&=\partial_t u_1(t,x)-\partial_t u_2(t,x),\\
--   \partial_t(w^2)(t,x)&=2w(t,x)\bigl(\partial_t u_1(t,x)-\partial_t u_2(t,x)\bigr).
--   \end{aligned}
--   $$
--
--   These auxiliary identities identify the derivative of the $L^2$ energy integrand pointwise without asserting differentiation under the spatial integral.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2EnergyInequality.lean, lines 83-149, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- **The abstract `timeDeriv` is a genuine time derivative at interior points.**

The fourth conjunct of `intervalDomainClassicalRegularity` asserts that for every
interior spatial point `x ∈ (0,1)` and interior time `t ∈ (0,T)` the time slice
`s ↦ u s x` is `DifferentiableAt`.  Since `intervalDomain.timeDeriv u t x` is by
definition `deriv (fun s => u s x) t`, this upgrades to a genuine `HasDerivAt`.
This is the per-`x`, single-time pointwise input of the time-Leibniz step. -/
theorem intervalDomain_timeDeriv_isGenuine
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {x : intervalDomain.Point} (hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => u s x) (intervalDomain.timeDeriv u t x) t := by
  have _ := hx
  -- Unpack the fourth regularity conjunct.
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (hreg.2.1 x t ht).1.1
  -- `timeDeriv u t x = deriv (fun s => u s x) t` definitionally.
  simpa [intervalDomain, intervalDomainClassicalRegularity] using hdiff.hasDerivAt
/-- **Pointwise time derivative of the difference `w = u₁ − u₂` at interior
points.**  At each interior `(x,t)` lying in the common time horizon, the time
slice `s ↦ u₁ s x − u₂ s x` has a genuine derivative equal to the difference of
the two `timeDeriv`s. -/
theorem intervalDomain_difference_hasDerivAt_time
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomain.Point → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {x : intervalDomain.Point} (hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (min T₁ T₂)) :
    HasDerivAt (fun s : ℝ => u₁ s x - u₂ s x)
      (intervalDomain.timeDeriv u₁ t x - intervalDomain.timeDeriv u₂ t x) t := by
  have ht1 : t ∈ Set.Ioo (0 : ℝ) T₁ :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht2 : t ∈ Set.Ioo (0 : ℝ) T₂ :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have h1 := intervalDomain_timeDeriv_isGenuine hsol₁ hx ht1
  have h2 := intervalDomain_timeDeriv_isGenuine hsol₂ hx ht2
  exact h1.sub h2
/-- **Pointwise time derivative of the squared difference `w²` at interior
points.**  Combining the chain rule with the genuine derivative of `w`, the
integrand `s ↦ (u₁ s x − u₂ s x)²` of the L² energy has, at each interior `(x,t)`
in the common horizon, time derivative `2 w · ∂τw` — the seed of the
`½ d/dτ ∫ w² = ∫ w·∂τw` energy identity. -/
theorem intervalDomain_difference_sq_hasDerivAt_time
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomain.Point → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {x : intervalDomain.Point} (hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (min T₁ T₂)) :
    HasDerivAt (fun s : ℝ => (u₁ s x - u₂ s x) ^ 2)
      (2 * (u₁ t x - u₂ t x) *
        (intervalDomain.timeDeriv u₁ t x - intervalDomain.timeDeriv u₂ t x)) t := by
  have hw := intervalDomain_difference_hasDerivAt_time hsol₁ hsol₂ hx ht
  -- Chain rule for the square: `d/ds (w s)^2 = 2 (w t) * w'`.
  have := hw.pow 2
  have hsimpa := this
  first
    | exact hsimpa
    | (have hsimpa := hsimpa;
       simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_comm, mul_assoc,
                  two_mul] at hsimpa ⊢; exact hsimpa)
end
end Chemotaxis.Paper2
end


