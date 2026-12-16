-- Prove2me | Definitions.hex_74.hex_ae.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyUniformGammaGeOne
-- name    : Chemotaxis_Paper2_IntervalDomainL2UEnergyUniformGammaGeOne
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:52.99593+00:00
-- url     : https://prove2.me/theorems/74aee212-626e-57fe-836a-960660d93203
-- title:
--   Lipschitz Bound for Powers with Exponent at Least One and Time-Uniform Upper-Bound Hypothesis
-- statement:
--   Fix a parameter set with $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$, $\chi_0\in\mathbb R$. Let $\lambda_k=k^2\pi^2$, $g_k=k\pi/(\mu+\lambda_k)$ and $w_k=1/(\mu+\lambda_k)$ for $k\ge0$. These are the gradient weights and the value weights of the Neumann resolvent $(-\partial_{xx}+\mu)^{-1}$ on $[0,1]$. For real $M$ put $$D_M=\nu\gamma M^{\gamma-1},\qquad F_M=2\nu M^{\gamma}\Bigl(\sum_{k\ge0}g_k^2\Bigr)^{1/2}.$$ Convergence of the series of squares is not asserted in this bundle.
--
--   The bundle defines three constants depending on $M$ and the parameters but not on any time, $$C_{\mathrm{grad}}(M)=4D_M^{2}\sum_{k\ge0}g_k^2,\qquad C_{\mathrm{val}}(M)=4D_M^{2}\sum_{k\ge0}w_k^2,$$ $$C_{\mathrm{flux}}(M)=3\Bigl(F_M^{2}+M^{2}\,C_{\mathrm{grad}}(M)+\bigl(M\,F_M\,\beta\bigr)^{2}\,C_{\mathrm{val}}(M)\Bigr).$$ It defines the uniform upper lift-bound hypothesis, a condition on the parameter set. It requires the following for every positive initial datum $u_0$ (a continuous bounded function on $[0,1]$ strictly positive on $(0,1)$), all $T_1,T_2>0$ and every pair of positive classical solutions $(u_1,v_1)$ on $(0,T_1)$ and $(u_2,v_2)$ on $(0,T_2)$ of the chemotaxis system on the unit interval with homogeneous Neumann conditions, both having initial trace $u_0$ in the supremum norm. There is a constant $M\ge0$ such that $$0\le\bar u_i(\tau,x)\le M\quad\text{for }i=1,2,\ \text{all }0<\tau<\min\{T_1,T_2\}\text{ and all }x\in[0,1].$$ No positive lower bound is required, and $M$ may depend on the pair but not on $\tau$.
--
--   The one auxiliary lemma is a scalar inequality. If $\gamma\ge1$, $M\ge0$ and $a,b\in[0,M]$, then $$|a^{\gamma}-b^{\gamma}|\le\gamma M^{\gamma-1}\,|a-b|.$$
--
--   The lemma gives a Lipschitz constant for the power nonlinearity on $[0,M]$ that does not require a positive lower bound, which is possible because $\gamma\ge1$. The three constants are explicit expressions in $M$, the parameters and the resolvent weights, with no dependence on time. The hypothesis records that for every such pair of solutions a single upper bound $M$ holds uniformly over the common time interval.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2UEnergyUniformGammaGeOne.lean, lines 39-874, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4b.hex_86.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyUniform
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
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
theorem rpow_lipschitz_on_Icc_zeroM_of_one_le_gamma
    {γ M : ℝ} (hγ : 1 ≤ γ) (hMnn : 0 ≤ M) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) M) (hb : b ∈ Set.Icc (0 : ℝ) M) :
    |a ^ γ - b ^ γ| ≤ γ * M ^ (γ - 1) * |a - b| := by
  have _ := hMnn
  set L : ℝ := γ * M ^ (γ - 1) with hL
  -- Derivative bound on `Icc 0 M`.
  have hbound : ∀ x ∈ Set.Icc (0:ℝ) M, ‖γ * x ^ (γ - 1)‖ ≤ L := by
    intro x hx
    have hxnn : 0 ≤ x := hx.1
    have hxle : x ≤ M := hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have : 0 ≤ γ := le_trans zero_le_one hγ
      have : 0 ≤ x ^ (γ - 1) := Real.rpow_nonneg hxnn _
      positivity)]
    -- `x^(γ-1) ≤ M^(γ-1)` (monotone since `γ-1 ≥ 0`).
    have hxbound : x ^ (γ - 1) ≤ M ^ (γ - 1) :=
      Real.rpow_le_rpow hxnn hxle (by linarith)
    have hγnn : 0 ≤ γ := le_trans zero_le_one hγ
    have : γ * x ^ (γ - 1) ≤ γ * M ^ (γ - 1) :=
      mul_le_mul_of_nonneg_left hxbound hγnn
    rwa [hL]
  -- MVT on the convex `Icc 0 M`.
  have hconv : Convex ℝ (Set.Icc (0:ℝ) M) := convex_Icc 0 M
  have hderiv : ∀ x ∈ Set.Icc (0:ℝ) M,
      HasDerivWithinAt (fun y : ℝ => y ^ γ) (γ * x ^ (γ - 1)) (Set.Icc (0:ℝ) M) x := by
    intro x _
    -- For `γ ≥ 1`, the `Or.inr` branch of `Real.hasDerivAt_rpow_const` applies (no `x ≠ 0`).
    exact (Real.hasDerivAt_rpow_const (Or.inr hγ)).hasDerivWithinAt
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt
/-- Explicit τ-independent uniform static gradient-control constant `Cgrad_zeroM(M)`. -/
def CgradQuantZeroM (p : CM2Params) (M : ℝ) : ℝ :=
  (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2)) ^ 2 * 4 *
    (p.ν * (p.γ * M ^ (p.γ - 1))) ^ 2
/-- Explicit τ-independent uniform static value-control constant `Cval_zeroM(M)`. -/
def CvalQuantZeroM (p : CM2Params) (M : ℝ) : ℝ :=
  (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2)) ^ 2 * 4 *
    (p.ν * (p.γ * M ^ (p.γ - 1))) ^ 2
/-- Explicit τ-independent flux constant `Cflux_zeroM(M)`. -/
def CfluxQuantZeroM (p : CM2Params) (M : ℝ) : ℝ :=
  3 * ((FgQuant p M)^2 + M^2 * CgradQuantZeroM p M +
    (M * FgQuant p M * p.β)^2 * CvalQuantZeroM p M)
/-- **The γ≥1 uniform UPPER-only lift-bound datum.**  For every solution pair sharing an
initial trace, the lifts stay in a fixed `[0,M]` on `[0,1]` over the whole overlap
interior.  NO positive lower bound required.  This is the genuinely-weaker hypothesis
made possible by `γ ≥ 1` (the source `x↦x^γ` Lipschitz constant `γ·M^{γ-1}` does not
require δ>0). -/
structure IntervalDomainUniformLiftBoundZeroM (p : CM2Params) : Prop where
  bound :
    ∀ {u₀ : intervalDomainPoint → ℝ},
      PositiveInitialDatum intervalDomain u₀ →
      ∀ {T₁ T₂ : ℝ}
        {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ},
      IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁ →
      IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂ →
      InitialTrace intervalDomain u₀ u₁ →
      InitialTrace intervalDomain u₀ u₂ →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ τ, 0 < τ → τ < min T₁ T₂ →
          (∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₁ τ) x ∈ Set.Icc (0:ℝ) M) ∧
          (∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₂ τ) x ∈ Set.Icc (0:ℝ) M)
end
end Chemotaxis.Paper2
end


