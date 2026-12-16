-- Prove2me | Definitions.hex_23.hex_dc.Def_Chemotaxis_PDE_Interval_IntervalCoupledClassicalBallEstimates
-- name    : Chemotaxis_PDE_Interval_IntervalCoupledClassicalBallEstimates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:01.714827+00:00
-- url     : https://prove2.me/theorems/23dcd16f-9a8e-549b-9599-e0e16e333240
-- title:
--   Interior Product Rule for the Linear Chemotaxis Flux
-- statement:
--   The representative for the divergence of the linear chemotaxis flux is defined by the product-rule expression below, where $u$ and $v$ denote the spatial lifts and $g$ and $H$ represent the first and second spatial derivatives of the elliptic signal supplied by the resolver.
--
--   $$
--   u_xg(1+v)^{-\beta}+uH(1+v)^{-\beta}-\beta ug^2(1+v)^{-\beta-1}
--   $$
--
--   An auxiliary identity states that this expression equals $\partial_x\bigl(uv_x/(1+v)^\beta\bigr)$ at every $x\in(0,1)$ for a classical solution.
--
--   The representative makes the interior divergence available in terms of the density, its first spatial derivative, and the resolver quantities.
-- source:
--   Chemotaxis/PDE/Interval/IntervalCoupledClassicalBallEstimates.lean, lines 256-506, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b6.hex_73.Def_Chemotaxis_PDE_Interval_IntervalResolverLaplacianTransfer
import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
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
open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain Chemotaxis.PDE MeasureTheory
open Chemotaxis.IntervalResolverLaplacianTransfer
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledClassicalBallEstimates
/-- **Closed-form representative for the chemotaxis divergence.**

On the open interior `(0,1)`, `intervalDomainChemotaxisDiv p u v` equals the
product-rule expansion using `resolverGradReal` for `∂ₓ(lift v)` and `RLap` for
`∂ₓ²(lift v)`:

```
chemDivRepr(u,v,y) := ∂ₓ(lift u)(y) · g(y) · q(y)
                    + lift u(y) · RLap(y) · q(y)
                    − p.β · lift u(y) · g(y)² · q′(y)
```

with `g = resolverGradReal p u`, `q = (1+lift v)^{-p.β}`,
`q′ = (1+lift v)^{-p.β-1}`.  This is the genuine C²-strength differential
identity; the equality `chemDiv = chemDivRepr` on `(0,1)` follows from
`solution_lift_v_deriv_eq_resolverGrad` + `deriv_resolverGradReal_eq_RLap` +
the quotient/product rule and is left as a documented gap. -/
def intervalChemDivRepr (p : CM2Params)
    (u v : intervalDomainPoint → ℝ) (y : intervalDomainPoint) : ℝ :=
  deriv (intervalDomainLift u) y.1 * resolverGradReal p u y.1
      * (1 + intervalDomainLift v y.1) ^ (-p.β)
    + intervalDomainLift u y.1 * intervalNeumannResolverRLap p u y
        * (1 + intervalDomainLift v y.1) ^ (-p.β)
    - p.β * intervalDomainLift u y.1
        * (resolverGradReal p u y.1)^2
        * (1 + intervalDomainLift v y.1) ^ (-p.β - 1)
/-- **Pointwise identity `chemDiv = chemDivRepr` at every interior `y`.**

At every interior point `y` of a paper-2 classical solution, the chemotaxis
divergence (the spatial derivative of `lift u · deriv(lift v) / (1+lift v)^β`)
equals the closed-form product-rule expansion `intervalChemDivRepr`:

  `deriv(lift u)·g·(1+lift v)^{-β} + lift u·RLap·(1+lift v)^{-β}
   − β · lift u · g² · (1+lift v)^{-β-1}`

where `g = resolverGradReal p (u τ)` (the `∂ₓ(lift v)` identification on
`(0,1)` from `solution_lift_v_deriv_eq_resolverGrad`) and `RLap` is
`∂ₓ(resolverGradReal)` (from `deriv_resolverGradReal_eq_RLap`).

Route: `HasDerivAt.div` on `(lift u · deriv(lift v))/(1+lift v)^β`, with
`HasDerivAt` for the numerator (product rule, with `deriv(lift v)` having
derivative `RLap` via `EventuallyEq` swap with `resolverGradReal` and
`resolverGradReal_hasDerivAt_RLap`) and `HasDerivAt` for the denominator
(chain rule for `^β` at base `1+lift v > 0`). -/
theorem intervalDomainChemotaxisDiv_eq_chemDivRepr_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : intervalDomainPoint} (hy_int : y.1 ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainChemotaxisDiv p (u τ) (v τ) y =
      intervalChemDivRepr p (u τ) (v τ) y := by
  classical
  -- Notation.
  set y₀ : ℝ := y.1 with hy₀
  have hy_Icc : y₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy_int
  -- C² interior regularity of `lift u` and `lift v` (conjunct 3).
  have hC2u : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have hC2v : ContDiffOn ℝ 2 (intervalDomainLift (v τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).2
  -- HasDerivAt for `lift u` at `y₀`.
  have hU_diff : DifferentiableAt ℝ (intervalDomainLift (u τ)) y₀ :=
    (hC2u.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hy_int)
  have hU_has : HasDerivAt (intervalDomainLift (u τ))
      (deriv (intervalDomainLift (u τ)) y₀) y₀ := hU_diff.hasDerivAt
  -- HasDerivAt for `lift v` at `y₀`.
  have hV_diff : DifferentiableAt ℝ (intervalDomainLift (v τ)) y₀ :=
    (hC2v.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hy_int)
  -- deriv (lift v) y₀ = resolverGradReal p (u τ) y₀ on the interior.
  have hdv_eq : deriv (intervalDomainLift (v τ)) y₀
      = resolverGradReal p (u τ) y₀ :=
    solution_lift_v_deriv_eq_resolverGrad hsol hτ hy_int
  set g₀ : ℝ := resolverGradReal p (u τ) y₀ with hg₀_def
  have hV_has : HasDerivAt (intervalDomainLift (v τ)) g₀ y₀ := by
    have h := hV_diff.hasDerivAt
    rw [hdv_eq] at h; exact h
  -- HasDerivAt for `deriv (lift v)` at `y₀`.  This requires switching from
  -- `deriv (lift v)` to `resolverGradReal p (u τ)` via `EventuallyEq` on a
  -- neighborhood of `y₀`, then applying `resolverGradReal_hasDerivAt_RLap`.
  have hdecay : SourceCoeffQuadraticDecay p (u τ) :=
    sourceCoeffQuadraticDecay_of_solution hsol hτ
  -- `deriv (lift v) =ᶠ resolverGradReal p (u τ)` on `Ioo (0,1)` (a nbhd of `y₀`).
  have hdv_eqOn : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      deriv (intervalDomainLift (v τ)) x = resolverGradReal p (u τ) x := by
    intro x hx
    exact solution_lift_v_deriv_eq_resolverGrad hsol hτ hx
  have hdv_eventuallyEq :
      deriv (intervalDomainLift (v τ)) =ᶠ[𝓝 y₀] resolverGradReal p (u τ) := by
    refine Filter.eventuallyEq_of_mem
      (IsOpen.mem_nhds isOpen_Ioo hy_int) ?_
    intro x hx
    exact hdv_eqOn x hx
  -- `HasDerivAt (resolverGradReal p (u τ)) (RLap …) y₀`.
  have hRgrad_has : HasDerivAt (fun z : ℝ => resolverGradReal p (u τ) z)
      (intervalNeumannResolverRLap p (u τ) ⟨y₀, hy_Icc⟩) y₀ :=
    resolverGradReal_hasDerivAt_RLap hdecay hy_Icc
  set H₀ : ℝ := intervalNeumannResolverRLap p (u τ) ⟨y₀, hy_Icc⟩ with hH₀_def
  have hW_has : HasDerivAt (deriv (intervalDomainLift (v τ))) H₀ y₀ :=
    hRgrad_has.congr_of_eventuallyEq hdv_eventuallyEq
  -- Positivity `1 + lift v y₀ > 0`.
  have hv_nn : 0 ≤ intervalDomainLift (v τ) y₀ :=
    solution_lift_v_nonneg_Icc hsol hτ y₀ hy_Icc
  set V₀ : ℝ := intervalDomainLift (v τ) y₀ with hV₀_def
  have hV₀_pos : 0 < 1 + V₀ := by linarith
  have hV₀_ne : (1 + V₀) ≠ 0 := ne_of_gt hV₀_pos
  -- HasDerivAt for `1 + lift v`.
  have hOnePlusV_has : HasDerivAt (fun z : ℝ => 1 + intervalDomainLift (v τ) z)
      g₀ y₀ := by
    have h := (hasDerivAt_const y₀ (1 : ℝ)).add hV_has
    have : (fun z : ℝ => (1 : ℝ) + intervalDomainLift (v τ) z)
        = (fun _ : ℝ => (1 : ℝ)) + intervalDomainLift (v τ) := by
      funext z; simp [Pi.add_apply]
    rw [this]
    have hzero : (0 : ℝ) + g₀ = g₀ := zero_add _
    simpa [hzero] using h
  -- HasDerivAt for `(1+V)^β` via chain rule.
  have hpow_at : HasDerivAt (fun x : ℝ => x ^ p.β)
      (p.β * (1 + V₀) ^ (p.β - 1)) (1 + V₀) :=
    Real.hasDerivAt_rpow_const (Or.inl hV₀_ne)
  have hD_has : HasDerivAt (fun z : ℝ => (1 + intervalDomainLift (v τ) z) ^ p.β)
      (p.β * (1 + V₀) ^ (p.β - 1) * g₀) y₀ := by
    have hcomp := hpow_at.comp y₀ hOnePlusV_has
    -- `hcomp : HasDerivAt ((fun x => x^β) ∘ (1 + lift v)) (β·(1+V₀)^(β-1) · g₀) y₀`
    have hsimpa := hcomp
    exact hsimpa
  set D₀ : ℝ := (1 + V₀) ^ p.β with hD₀_def
  have hD₀_pos : 0 < D₀ := Real.rpow_pos_of_pos hV₀_pos _
  have hD₀_ne : D₀ ≠ 0 := ne_of_gt hD₀_pos
  -- HasDerivAt for the numerator `lift u · deriv (lift v)`.
  have hN_has : HasDerivAt
      (fun z : ℝ => intervalDomainLift (u τ) z * deriv (intervalDomainLift (v τ)) z)
      (deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
        + intervalDomainLift (u τ) y₀ * H₀) y₀ := by
    have := hU_has.mul hW_has
    have hsimpa := this
    exact hsimpa
  -- HasDerivAt for the chemotactic-flux quotient.
  have hQ_has : HasDerivAt
      (fun z : ℝ => intervalDomainLift (u τ) z * deriv (intervalDomainLift (v τ)) z
        / (1 + intervalDomainLift (v τ) z) ^ p.β)
      (((deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
            + intervalDomainLift (u τ) y₀ * H₀) * D₀
          - intervalDomainLift (u τ) y₀ * deriv (intervalDomainLift (v τ)) y₀
              * (p.β * (1 + V₀) ^ (p.β - 1) * g₀))
          / D₀ ^ 2) y₀ := by
    have := hN_has.div hD_has hD₀_ne
    -- Reshape the explicit `(1 + lift v _)^β` denominator to `D₀`.
    have hsimpa := this
    exact hsimpa
  -- `.deriv` of `hQ_has` gives the LHS in the divider form.  Unfold chemotaxisDiv.
  have hLHS : intervalDomainChemotaxisDiv p (u τ) (v τ) y
      = ((deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
            + intervalDomainLift (u τ) y₀ * H₀) * D₀
          - intervalDomainLift (u τ) y₀ * deriv (intervalDomainLift (v τ)) y₀
              * (p.β * (1 + V₀) ^ (p.β - 1) * g₀)) / D₀ ^ 2 := by
    unfold intervalDomainChemotaxisDiv
    exact hQ_has.deriv
  -- Now algebraically simplify the RHS of `hLHS` to `intervalChemDivRepr p (u τ) (v τ) y`.
  -- Use:  `D₀ = (1+V₀)^β`, hence
  --       `1/D₀ = (1+V₀)^(-β)`, and
  --       `(1+V₀)^(β-1) / D₀^2 = (1+V₀)^(β-1) * (1+V₀)^(-2β) = (1+V₀)^(-β-1)`.
  have hD₀_eq : D₀ = (1 + V₀) ^ p.β := hD₀_def
  -- Key rpow identities (using `1+V₀ > 0`).
  have hrpow_neg_β : (1 + V₀) ^ (-p.β) = ((1 + V₀) ^ p.β)⁻¹ :=
    Real.rpow_neg hV₀_pos.le p.β
  have hrpow_neg_β_minus1 : (1 + V₀) ^ (-p.β - 1) = ((1 + V₀) ^ (p.β + 1))⁻¹ := by
    have h := Real.rpow_neg hV₀_pos.le (p.β + 1)
    have : -(p.β + 1) = -p.β - 1 := by ring
    rw [this] at h; exact h
  -- `D₀^2 = (1+V₀)^(2β)` and `(1+V₀)^(β-1) / (1+V₀)^(2β) = (1+V₀)^(-β-1)`.
  have hD₀_sq : D₀ ^ 2 = (1 + V₀) ^ (2 * p.β) := by
    have h1 : D₀ ^ 2 = ((1 + V₀) ^ p.β) ^ (2 : ℕ) := by rw [hD₀_eq]
    rw [h1, ← Real.rpow_natCast ((1 + V₀) ^ p.β) 2,
        ← Real.rpow_mul hV₀_pos.le]
    congr 1; push_cast; ring
  -- `(1+V₀)^(β-1) / (1+V₀)^(2β) = (1+V₀)^(β-1 - 2β) = (1+V₀)^(-β-1)`.
  have hrpow_combine : (1 + V₀) ^ (p.β - 1) / (1 + V₀) ^ (2 * p.β)
      = (1 + V₀) ^ (-p.β - 1) := by
    rw [← Real.rpow_sub hV₀_pos]
    congr 1; ring
  -- Plug everything in.  Use `deriv(lift v) y₀ = g₀`.
  have hRHS_simplify :
      ((deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
          + intervalDomainLift (u τ) y₀ * H₀) * D₀
        - intervalDomainLift (u τ) y₀ * deriv (intervalDomainLift (v τ)) y₀
            * (p.β * (1 + V₀) ^ (p.β - 1) * g₀)) / D₀ ^ 2
      = intervalChemDivRepr p (u τ) (v τ) y := by
    -- Substitute `deriv (lift v) y₀ = g₀`.
    rw [hdv_eq]
    -- Now everything is in `g₀, H₀, V₀, U(y₀), D₀ = (1+V₀)^β`.
    -- Split the division.
    have hsplit :
        ((deriv (intervalDomainLift (u τ)) y₀ * g₀
            + intervalDomainLift (u τ) y₀ * H₀) * D₀
          - intervalDomainLift (u τ) y₀ * g₀
              * (p.β * (1 + V₀) ^ (p.β - 1) * g₀)) / D₀ ^ 2
        = (deriv (intervalDomainLift (u τ)) y₀ * g₀ * (1 / D₀)
          + intervalDomainLift (u τ) y₀ * H₀ * (1 / D₀))
            - p.β * intervalDomainLift (u τ) y₀ * g₀ ^ 2
                * ((1 + V₀) ^ (p.β - 1) / D₀ ^ 2) := by
      have hD₀_sq_ne : D₀ ^ 2 ≠ 0 := pow_ne_zero 2 hD₀_ne
      field_simp
    rw [hsplit]
    -- `1 / D₀ = (1+V₀)^(-β)`.
    have h1D₀ : (1 : ℝ) / D₀ = (1 + V₀) ^ (-p.β) := by
      rw [hrpow_neg_β, hD₀_eq, one_div]
    rw [h1D₀]
    -- `(1+V₀)^(β-1) / D₀^2 = (1+V₀)^(-β-1)`.
    rw [hD₀_sq, hrpow_combine]
    -- Identify `H₀` with `intervalNeumannResolverRLap p (u τ) y` (same fun on `.1`).
    have hH₀_eq : H₀ = intervalNeumannResolverRLap p (u τ) y := by
      rw [hH₀_def]
    -- Unfold `intervalChemDivRepr` and `set`s so the polynomial identity can be
    -- closed by `ring`.
    unfold intervalChemDivRepr
    -- After unfolding RHS, the `set` abbreviations on the LHS are `g₀, V₀, H₀, y₀`.
    -- Substitute each in terms of the actual expressions, then match via `ring`.
    rw [hg₀_def, hV₀_def, hH₀_eq, hy₀]
  rw [hLHS, hRHS_simplify]
end Chemotaxis.IntervalCoupledClassicalBallEstimates
end
end


