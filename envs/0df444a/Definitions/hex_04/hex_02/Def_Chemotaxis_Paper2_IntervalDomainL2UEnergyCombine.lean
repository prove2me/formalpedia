-- Prove2me | Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
-- name    : Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:10:57.866076+00:00
-- url     : https://prove2.me/theorems/04029506-6356-5d9f-9d7e-135d05392396
-- title:
--   Resolvent gradient series, chemotactic flux regularity and endpoint vanishing on the unit interval
-- statement:
--   Fix a parameter record $p$ of the chemotaxis system with logistic growth, containing in particular $a,b\ge0$, $\alpha,\gamma,\mu,\nu>0$, $\beta\ge0$ and the sensitivity $\chi_0$. For a profile $f$ on $[0,1]$ write $\tilde f$ for its extension by zero to $\mathbb R$. A positive classical solution on the horizon $T>0$ is a pair $(u,v)$ of time dependent profiles on $[0,1]$ with $u>0$ and $v\ge0$ for $0<t<T$, solving on $(0,1)$ for $0<t<T$
--   $$
--   u_t=u_{xx}-\chi_0\Bigl(\frac{u\,v_x}{(1+v)^{\beta}}\Bigr)_x+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--   with homogeneous Neumann conditions at $x=0$ and $x=1$, such that for every $t\in(0,T)$ the slices $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on the closed interval $[0,1]$ and have vanishing derivative of $v$ at both endpoints. The profiles $u,v$ and the time derivatives of $u,v$, which exist at every point of $[0,1]$ for $t\in(0,T)$, are jointly continuous in time and space on $(0,T)\times[0,1]$.
--
--   For a profile $w$ on $[0,1]$ let $\widehat g_k$, $k\ge0$, be the Neumann cosine coefficients of the elliptic source $\nu w^{\gamma}$ and let $\widehat v_k=(\mu+(k\pi)^2)^{-1}\widehat g_k$ be the resolved coefficients, so that the elliptic problem $-z''+\mu z=\nu w^{\gamma}$ with Neumann conditions has the solution $z(x)=\sum_{k\ge0}\operatorname{Re}(\widehat v_k)\cos(k\pi x)$. The resolvent gradient series is the termwise derivative
--   $$
--   G_w(x)=-\sum_{k\ge0}\operatorname{Re}(\widehat v_k)\,k\pi\,\sin(k\pi x),\qquad x\in\mathbb R.
--   $$
--
--   The objects defined in this bundle are the following. The second derivative series of the resolvent is
--   $$
--   H_w(z)=-\sum_{k\ge0}\operatorname{Re}(\widehat v_k)\,(k\pi)^2\cos(k\pi z),\qquad z\in\mathbb R.
--   $$
--   For profiles $w$ and $z$ on $[0,1]$ the chemotactic flux, as a function on $\mathbb R$, is
--   $$
--   J[w,z](y)=\frac{\tilde w(y)\,\tilde z\,'(y)}{(1+\tilde z(y))^{\beta}},
--   $$
--   and its representative, in which the derivative of $\tilde z$ is replaced by the resolvent gradient of $w$ and the quotient is written as a product, is
--   $$
--   J^{\mathrm{rep}}[w,z](y)=\tilde w(y)\,G_w(y)\,(1+\tilde z(y))^{-\beta}.
--   $$
--
--   The remaining statements are auxiliary facts. Let $(u,v)$ be a positive classical solution on the horizon $T$.
--
--   First, $G_w(0)=G_w(1)=0$ for every profile $w$, since every term of the series carries a factor $\sin(k\pi\cdot 0)$ or $\sin(k\pi)$. For every $t\in(0,T)$ and every $x\in[0,1]$ one has $\partial_x\tilde v(t,x)=G_{u(t)}(x)$. On $(0,1)$ this is the identification of the spatial derivative of the chemical concentration with the resolvent gradient, and at the endpoints both sides vanish by the Neumann condition.
--
--   Second, assume that $w$ satisfies quadratic decay of the source coefficients, that is, there is $C\ge0$ with $|\operatorname{Re}\widehat g_k|\le C/(k\pi)^2$ for all integers $k\ge1$. Then $H_w$ is continuous on $\mathbb R$, and for every $z\in\mathbb R$ the function $G_w$ is differentiable at $z$ with derivative $H_w(z)$. Consequently $G_w$ is continuously differentiable on $[0,1]$. For a positive classical solution this conclusion holds for $w=u(\tau)$ at every $\tau\in(0,T)$, without further assumption.
--
--   Third, for every $\tau\in(0,T)$ one has $\tilde v(\tau,x)\ge0$ for all $x\in[0,1]$, in particular on $(0,1)$. The flux vanishes at both endpoints, $J[u(\tau),v(\tau)](0)=J[u(\tau),v(\tau)](1)=0$. The flux $J[u(\tau),v(\tau)]$ is continuously differentiable on $(0,1)$. This is first stated conditionally on the hypothesis that $\tilde v(\tau,\cdot)\ge0$ on $(0,1)$, and then for solutions without that hypothesis, because it is satisfied by every positive classical solution. The flux is also continuously differentiable on the closed interval $[0,1]$. The derivative of the flux is interval integrable over $[0,1]$ with respect to Lebesgue measure.
--
--   Fourth, for profiles $u_1,u_2$ and every $\tau,y\in\mathbb R$ the zero extension of $u_1(\tau)-u_2(\tau)$ satisfies $\widetilde{(u_1(\tau)-u_2(\tau))}(y)=\tilde u_1(\tau,y)-\tilde u_2(\tau,y)$. For two positive classical solutions $(u_1,v_1)$ and $(u_2,v_2)$ with the same parameter record, horizons $T_1,T_2$, let $w(s,y)=\widetilde{(u_1(s)-u_2(s))}(y)$ and let
--   $$
--   q(s,y)=2\,w(s,y)\,\partial_s w(s,y)
--   $$
--   be the time derivative field of $w^2$. If $\tau\in\mathbb R$, $\delta>0$ and $[\tau-\delta,\tau+\delta]\subseteq(0,\min\{T_1,T_2\})$, then $q$ is continuous on $[\tau-\delta,\tau+\delta]\times[0,1]$.
--
--   These facts identify the chemical gradient on the whole closed interval with the termwise differentiated resolvent series, give the closed interval regularity and endpoint vanishing of the chemotactic flux, and provide continuity of the time derivative field of the squared density difference on closed time slabs. They supply the regularity and boundary inputs needed to integrate the chemotactic term against a density difference over $[0,1]$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2UEnergyCombine.lean, lines 41-1269, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ce.hex_fe.Def_Chemotaxis_Paper2_IntervalDomainL2StaticVDifference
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
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- On the open interior `(0,1)`, the genuine spatial derivative of the solution's
`v(·,t)` equals the resolver gradient series `resolverGradReal p (u t)`. -/
theorem solution_lift_v_deriv_eq_resolverGrad
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  classical
  -- The resolver cosine value series.
  set S : ℝ → ℝ := fun z : ℝ =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
      Real.cos ((k : ℝ) * Real.pi * z) with hS
  -- `S` has derivative `resolverGradReal` at `x` (via the gradient bridge).
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hSderiv : HasDerivAt S (intervalNeumannResolverRGrad p (u t) ⟨x, hxIcc⟩) x := by
    rw [hS]; exact solution_resolver_grad_hasDerivAt hsol ht hxIcc
  -- `lift (v t)` agrees with `S` on the open `(0,1)` (step (1) + `resolverR_apply_eq`).
  have hEq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, intervalDomainLift (v t) y = S y := by
    intro y hy
    have h1 := solution_v_eq_resolver_pointwise_of_solution_interior hsol ht hy
    rw [resolverR_apply_eq] at h1
    rw [hS]; exact h1.symm
  -- `deriv` is local: agreement on the open nbhd `(0,1)` ⇒ equal derivatives.
  have hloc : intervalDomainLift (v t) =ᶠ[𝓝 x] S := by
    refine Filter.eventuallyEq_of_mem ?_ hEq
    exact IsOpen.mem_nhds isOpen_Ioo hx
  rw [hloc.deriv_eq, hSderiv.deriv, resolverGradReal_eq p (u t) ⟨x, hxIcc⟩]
/-- `resolverGradReal p u 0 = 0`: every term carries `sin(kπ·0) = 0`. -/
theorem resolverGradReal_zero (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    resolverGradReal p u 0 = 0 := by
  unfold resolverGradReal
  have : (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
      (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * (0:ℝ)))) = fun _ => 0 := by
    funext k; simp
  rw [this, tsum_zero]
/-- `resolverGradReal p u 1 = 0`: every term carries `sin(kπ·1) = sin(kπ) = 0`. -/
theorem resolverGradReal_one (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    resolverGradReal p u 1 = 0 := by
  unfold resolverGradReal
  have : (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
      (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * (1:ℝ)))) = fun _ => 0 := by
    funext k
    have hsin : Real.sin ((k : ℝ) * Real.pi * 1) = 0 := by
      rw [mul_one]; exact Real.sin_nat_mul_pi k
    rw [hsin]; ring
  rw [this, tsum_zero]
/-- On the CLOSED interval `[0,1]`, `deriv(lift v) = resolverGradReal p (u t)`.
Interior agreement is `solution_lift_v_deriv_eq_resolverGrad`; at the endpoints both
sides are `0` (Neumann: `deriv(lift v) 0 = deriv(lift v) 1 = 0` from conjunct 7, and
`resolverGradReal` vanishes at `0,1` since every sine term does). -/
theorem solution_lift_v_deriv_eq_resolverGrad_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · -- `x = 0`
    subst hx0
    have hbc0 : deriv (intervalDomainLift (v t)) 0 = 0 :=
      (hsol.regularity.2.2.2.2.1 t ht).2.2.1
    rw [hbc0, resolverGradReal_zero]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · -- `x = 1`
      subst hx1
      have hbc1 : deriv (intervalDomainLift (v t)) 1 = 0 :=
        (hsol.regularity.2.2.2.2.1 t ht).2.2.2
      rw [hbc1, resolverGradReal_one]
    · -- interior
      exact solution_lift_v_deriv_eq_resolverGrad hsol ht ⟨hx0, hx1⟩
/-- The termwise SECOND-derivative cosine series of the resolver gradient:
`z ↦ ∑ₖ (v̂_k).re · (−(kπ)² · cos(kπ z))`.  This is the derivative of
`resolverGradReal p u` once the gradient `ℓ¹` (second-derivative) majorant
`∑ₖ |(v̂_k).re|·(kπ)²` is summable. -/
noncomputable def resolverGrad2Real (p : CM2Params) (u : intervalDomainPoint → ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
    (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * z))
/-- **(B)-helper: `resolverGrad2Real p (u τ)` is continuous on ℝ.**  Uniform-limit
of continuous terms under the summable second-derivative majorant
`∑ₖ |(v̂_k).re|·(kπ)²` (from source quadratic decay). -/
theorem resolverGrad2Real_continuous_of_sourceDecay
    {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p w) :
    Continuous (fun z : ℝ => resolverGrad2Real p w z) := by
  have hmaj :=
    Chemotaxis.IntervalResolverGradientTransfer.resolverGrad2_majorant_summable_of_sourceDecay
      hdecay.C_nonneg hdecay.decay
  refine continuous_tsum (fun k => ?_) hmaj (fun k z => ?_)
  · exact continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (by fun_prop)))
  · rw [Real.norm_eq_abs, abs_mul]
    have hcos : |(-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * z))|
        ≤ ((k : ℝ) * Real.pi) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ) * Real.pi) ^ 2)]
      have h1 : |Real.cos ((k : ℝ) * Real.pi * z)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [sq_nonneg ((k:ℝ) * Real.pi), abs_nonneg (Real.cos ((k : ℝ) * Real.pi * z)), h1]
    exact mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
/-- **(B): `resolverGradReal p (u τ)` has derivative `resolverGrad2Real p (u τ)` at
every real point**, for a positive classical solution.  Via the second-derivative
bridge `resolverGrad_hasDerivAt_grad2` fed the summable `∑ |(v̂_k).re|·(kπ)²` from
source decay.  (`resolverGradReal` is definitionally the sine series.) -/
theorem resolverGradReal_hasDerivAt_of_sourceDecay
    {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p w) (z : ℝ) :
    HasDerivAt (fun y : ℝ => resolverGradReal p w y) (resolverGrad2Real p w z) z := by
  have hmaj :=
    Chemotaxis.IntervalResolverGradientTransfer.resolverGrad2_majorant_summable_of_sourceDecay
      hdecay.C_nonneg hdecay.decay
  -- `resolverGradReal p w` is definitionally the sine series; `resolverGrad2Real`
  -- is the termwise second-derivative cosine series — exactly the bridge conclusion.
  exact Chemotaxis.IntervalResolverGradientTransfer.resolverGrad_hasDerivAt_grad2 hmaj z
/-- **(B): `resolverGradReal p (u τ)` is `C¹` on `Icc 0 1`.**  It is differentiable
everywhere with derivative `resolverGrad2Real p (u τ)` (a uniformly-convergent
continuous series), so by `contDiff_one_iff_deriv` it is `C¹` on all of ℝ, hence on
the closed `[0,1]`.  This is the missing closed-interval input for the flux factor
`∂ₓ(lift v) = resolverGradReal` of `flux_contDiffOn_Icc`. -/
theorem resolverGradReal_contDiffOn_Icc_of_sourceDecay
    {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p w) :
    ContDiffOn ℝ 1 (fun x : ℝ => resolverGradReal p w x) (Set.Icc (0:ℝ) 1) := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => resolverGradReal p w y) (resolverGrad2Real p w z) z :=
    fun z => resolverGradReal_hasDerivAt_of_sourceDecay hdecay z
  have hdiff : Differentiable ℝ (fun x : ℝ => resolverGradReal p w x) :=
    fun z => (hderiv z).differentiableAt
  -- `deriv (resolverGradReal …) = resolverGrad2Real …`, which is continuous.
  have hderiv_eq : deriv (fun y : ℝ => resolverGradReal p w y)
      = fun z => resolverGrad2Real p w z := by
    funext z; exact (hderiv z).deriv
  have hcontD : Continuous (deriv (fun y : ℝ => resolverGradReal p w y)) := by
    rw [hderiv_eq]; exact resolverGrad2Real_continuous_of_sourceDecay hdecay
  have hC1 : ContDiff ℝ 1 (fun x : ℝ => resolverGradReal p w x) :=
    contDiff_one_iff_deriv.2 ⟨hdiff, hcontD⟩
  exact hC1.contDiffOn
/-- Classical-solution corollary of `resolverGradReal_contDiffOn_Icc_of_sourceDecay`. -/
theorem resolverGradReal_contDiffOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 1 (fun x : ℝ => resolverGradReal p (u τ) x) (Set.Icc (0:ℝ) 1) :=
  resolverGradReal_contDiffOn_Icc_of_sourceDecay (sourceCoeffQuadraticDecay_of_solution hsol hτ)
/-- The chemotaxis flux of a solution, as a plain real function on ℝ. -/
def intervalFlux (p : CM2Params) (u v : intervalDomainPoint → ℝ) (y : ℝ) : ℝ :=
  intervalDomainLift u y * deriv (intervalDomainLift v) y /
    (1 + intervalDomainLift v y) ^ p.β
/-- The continuous interior representative of the flux: `deriv(lift v)` replaced by
`resolverGradReal` and the quotient written as a product with `(1+v)^{-β}`.  Equal to
`intervalFlux` on the open interior `(0,1)` (where `deriv(lift v) = resolverGradReal`
and `a/b^β = a·b^{-β}` for `b > 0`). -/
def intervalFluxRepr (p : CM2Params) (u v : intervalDomainPoint → ℝ) (y : ℝ) : ℝ :=
  intervalDomainLift u y * resolverGradReal p u y *
    (1 + intervalDomainLift v y) ^ (-p.β)
/-- **Nonnegativity of the lifted chemical concentration, for free from a solution.**
A paper solution is a positive classical solution: `v ≥ 0` on the closed domain
(`IsPaper2ClassicalSolution.v_nonneg`).  For `x ∈ [0,1]` the lift `intervalDomainLift
(v τ) x` equals `v τ ⟨x, _⟩`, hence `≥ 0`.  This discharges every `hvnn`-style
hypothesis without an extra assumption. -/
theorem solution_lift_v_nonneg_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ intervalDomainLift (v τ) x := by
  intro x hx
  simp only [intervalDomainLift, hx, dif_pos]
  exact hsol.v_nonneg hτ.1 hτ.2
/-- Interior version of `solution_lift_v_nonneg_Icc` (`x ∈ (0,1) ⊆ [0,1]`). -/
theorem solution_lift_v_nonneg_Ioo
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 ≤ intervalDomainLift (v τ) x :=
  fun x hx => solution_lift_v_nonneg_Icc hsol hτ x (Set.Ioo_subset_Icc_self hx)
/-- **(B) flux endpoint vanishing.**  `fluxᵢ(τ,0) = fluxᵢ(τ,1) = 0` — the genuine
homogeneous-Neumann content (`∂ₓvᵢ = 0` at the endpoints, conjunct 7).  This is the
boundary datum `F 0 = F 1 = 0` consumed by `intervalFluxByParts`. -/
theorem flux_endpoint_zero
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    intervalFlux p (u τ) (v τ) 0 = 0 ∧ intervalFlux p (u τ) (v τ) 1 = 0 := by
  have hreg := (hsol.regularity.2.2.2.2.1 τ hτ).2
  have hbc0 : deriv (intervalDomainLift (v τ)) 0 = 0 := hreg.2.1
  have hbc1 : deriv (intervalDomainLift (v τ)) 1 = 0 := hreg.2.2
  refine ⟨?_, ?_⟩
  · unfold intervalFlux; rw [hbc0]; simp
  · unfold intervalFlux; rw [hbc1]; simp
/-- **(B) flux C¹ regularity on the interior `(0,1)`.**  Each `fluxᵢ(τ,·)` is `C¹`
on the open interior `(0,1)`: `fluxᵢ = lift(uᵢ)·∂ₓ(lift vᵢ)/(1+lift vᵢ)^β`, where
`lift uᵢ` is `C²` (conjunct 7, so `C¹`), `∂ₓ(lift vᵢ) = deriv(lift vᵢ)` is `C¹`
(`lift vᵢ` is `C²`, so its derivative is `C¹` on the interior), and `(1+lift vᵢ)^{-β}`
is `C¹` (rpow on the positive base `1+v ≥ 1 > 0`, using `hvnn`).  Hence
`chemDivᵢ = ∂ₓ(fluxᵢ)` is well-defined on the interior, which is exactly where the
chemotaxis integration-by-parts integrates. -/
theorem flux_contDiffOn_Ioo
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hvnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ intervalDomainLift (v τ) x) :
    ContDiffOn ℝ 1 (intervalFlux p (u τ) (v τ)) (Set.Ioo (0:ℝ) 1) := by
  have hreg := hsol.regularity.1 τ hτ
  -- interior `C²` of `lift u` and `lift v`.
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) := hreg.1
  have hCv : ContDiffOn ℝ 2 (intervalDomainLift (v τ)) (Set.Ioo (0:ℝ) 1) := hreg.2
  -- `lift u` is `C¹` on the interior.
  have hu1 : ContDiffOn ℝ 1 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    hCu.of_le (by norm_num)
  -- `deriv (lift v)` is `C¹` on the open interior (derivative of a `C²` function;
  -- `deriv = derivWithin` on the open set, and `ContDiffOn.deriv_of_isOpen`).
  have hdv1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift (v τ))) (Set.Ioo (0:ℝ) 1) := by
    have hderivWithin : ContDiffOn ℝ 1
        (derivWithin (intervalDomainLift (v τ)) (Set.Ioo (0:ℝ) 1)) (Set.Ioo (0:ℝ) 1) :=
      hCv.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
    refine hderivWithin.congr (fun x hx => ?_)
    exact (derivWithin_of_isOpen isOpen_Ioo hx).symm
  -- `(1+lift v)^{-β}` is `C¹` on the interior (rpow on positives).
  have hbase1 : ContDiffOn ℝ 1 (fun x => 1 + intervalDomainLift (v τ) x)
      (Set.Ioo (0:ℝ) 1) := contDiffOn_const.add (hCv.of_le (by norm_num))
  have hne : ∀ x ∈ Set.Ioo (0:ℝ) 1, (1 + intervalDomainLift (v τ) x) ≠ 0 := by
    intro x hx; have := hvnn x hx; positivity
  have hq1 : ContDiffOn ℝ 1 (fun x => (1 + intervalDomainLift (v τ) x) ^ (-p.β))
      (Set.Ioo (0:ℝ) 1) := hbase1.rpow_const_of_ne hne
  -- assemble: flux = (lift u · deriv(lift v)) · (1+lift v)^{-β} (quotient as product).
  have hprod : ContDiffOn ℝ 1
      (fun x => intervalDomainLift (u τ) x * deriv (intervalDomainLift (v τ)) x
        * (1 + intervalDomainLift (v τ) x) ^ (-p.β)) (Set.Ioo (0:ℝ) 1) :=
    (hu1.mul hdv1).mul hq1
  refine hprod.congr (fun x hx => ?_)
  -- `a·g/(1+v)^β = a·g·(1+v)^{-β}` (base `> 0`).
  have hbase_pos : (0:ℝ) < 1 + intervalDomainLift (v τ) x := by
    have := hvnn x hx; linarith
  unfold intervalFlux
  rw [div_eq_mul_inv, ← Real.rpow_neg hbase_pos.le]
/-- **(B) flux C¹ on the interior, holds for solutions.**  The `hvnn`
hypothesis of `flux_contDiffOn_Ioo` is supplied for free by paper positivity
(`v ≥ 0`), via `solution_lift_v_nonneg_Ioo`. -/
theorem flux_contDiffOn_Ioo_of_solution
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 1 (intervalFlux p (u τ) (v τ)) (Set.Ioo (0:ℝ) 1) :=
  flux_contDiffOn_Ioo hsol hτ (solution_lift_v_nonneg_Ioo hsol hτ)
/-- **(B) flux C¹ regularity on the CLOSED interval `[0,1]`, for a positive
classical solution.**  All three factors of `flux = lift(u)·∂ₓ(lift v)/(1+lift v)^β`
are now `C¹` on the *closed* `[0,1]`:

  * `lift u` is `C²` on `Icc 0 1` (regularity conjunct 7), hence `C¹`;
  * `∂ₓ(lift v) = deriv(lift v)` equals `resolverGradReal p (u τ)` on all of `[0,1]`
    (`solution_lift_v_deriv_eq_resolverGrad_Icc`: interior + endpoint vanishing), and
    `resolverGradReal` is `C¹` on `[0,1]` via the second-derivative cosine majorant
    `∑ |(v̂_k).re|·(kπ)² < ∞` (`resolverGradReal_contDiffOn_Icc`);
  * `(1+lift v)^{-β}` is `C¹` (rpow on the positive base `1+v ≥ 1 > 0`, from `v ≥ 0`).

This is the two-sided-endpoint-derivative input that lets `intervalFluxByParts` be
applied on the closed interval `uIcc 0 1`. -/
theorem flux_contDiffOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 1 (intervalFlux p (u τ) (v τ)) (Set.Icc (0:ℝ) 1) := by
  have hvnn : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ intervalDomainLift (v τ) x :=
    solution_lift_v_nonneg_Icc hsol hτ
  -- closed-Icc C² of `lift u` and `lift v` (conjunct 7).
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.1
  have hCv : ContDiffOn ℝ 2 (intervalDomainLift (v τ)) (Set.Icc (0:ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 τ hτ).2.1
  -- `lift u` is `C¹` on `[0,1]`.
  have hu1 : ContDiffOn ℝ 1 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    hCu.of_le (by norm_num)
  -- `deriv (lift v)` is `C¹` on `[0,1]`: it equals `resolverGradReal p (u τ)` there,
  -- and the latter is `C¹` (second-derivative majorant).
  have hdv1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift (v τ))) (Set.Icc (0:ℝ) 1) := by
    refine (resolverGradReal_contDiffOn_Icc hsol hτ).congr (fun x hx => ?_)
    exact solution_lift_v_deriv_eq_resolverGrad_Icc hsol hτ hx
  -- `(1+lift v)^{-β}` is `C¹` on `[0,1]` (rpow on positives).
  have hbase1 : ContDiffOn ℝ 1 (fun x => 1 + intervalDomainLift (v τ) x)
      (Set.Icc (0:ℝ) 1) := contDiffOn_const.add (hCv.of_le (by norm_num))
  have hne : ∀ x ∈ Set.Icc (0:ℝ) 1, (1 + intervalDomainLift (v τ) x) ≠ 0 := by
    intro x hx; have := hvnn x hx; positivity
  have hq1 : ContDiffOn ℝ 1 (fun x => (1 + intervalDomainLift (v τ) x) ^ (-p.β))
      (Set.Icc (0:ℝ) 1) := hbase1.rpow_const_of_ne hne
  -- assemble: flux = (lift u · deriv(lift v)) · (1+lift v)^{-β} on `[0,1]`.
  have hprod : ContDiffOn ℝ 1
      (fun x => intervalDomainLift (u τ) x * deriv (intervalDomainLift (v τ)) x
        * (1 + intervalDomainLift (v τ) x) ^ (-p.β)) (Set.Icc (0:ℝ) 1) :=
    (hu1.mul hdv1).mul hq1
  refine hprod.congr (fun x hx => ?_)
  have hbase_pos : (0:ℝ) < 1 + intervalDomainLift (v τ) x := by
    have := hvnn x hx; linarith
  unfold intervalFlux
  rw [div_eq_mul_inv, ← Real.rpow_neg hbase_pos.le]
/-- The lift of the `u`-difference as an `ℝ → ℝ` function, equal on `[0,1]` to
`lift(u₁ τ) − lift(u₂ τ)`. -/
theorem intervalDomainLift_uDiff_eq
    (u₁ u₂ : ℝ → intervalDomainPoint → ℝ) (τ : ℝ) (y : ℝ) :
    intervalDomainLift (fun x => u₁ τ x - u₂ τ x) y
      = intervalDomainLift (u₁ τ) y - intervalDomainLift (u₂ τ) y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0:ℝ) 1
  · simp [hy]
  · simp [hy]
/-- Interval-integrability of `deriv (intervalFlux p (u τ)(v τ))` over `[0,1]`:
the flux is `C¹` on the closed `[0,1]` (`flux_contDiffOn_Icc`), so `derivWithin …
Icc` is continuous on the compact `[0,1]` (integrable), and `deriv = derivWithin`
on the open interior (the two null endpoints don't affect integrability). -/
theorem solution_deriv_flux_intervalIntegrable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    IntervalIntegrable (deriv (intervalFlux p (u τ) (v τ))) volume 0 1 := by
  classical
  set f : ℝ → ℝ := intervalFlux p (u τ) (v τ) with hfdef
  have hC1c : ContDiffOn ℝ 1 f (Set.Icc (0:ℝ) 1) := flux_contDiffOn_Icc hsol hτ
  have hC1o : ContDiffOn ℝ 1 f (Set.Ioo (0:ℝ) 1) := flux_contDiffOn_Ioo_of_solution hsol hτ
  have huniq : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  -- continuous closed-Icc derivative.
  have hdWcont : ContinuousOn (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.Icc (0:ℝ) 1) :=
    hC1c.continuousOn_derivWithin huniq (by norm_num)
  have hdWint : IntervalIntegrable (derivWithin f (Set.Icc (0:ℝ) 1)) volume 0 1 := by
    have : ContinuousOn (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hdWcont
    exact this.intervalIntegrable
  -- `deriv f = derivWithin f Icc` on the open interior.
  have heq : Set.EqOn (deriv f) (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.Ioo (0:ℝ) 1) := by
    intro z hz
    have hd : DifferentiableAt ℝ f z :=
      (hC1o.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hz)
    rw [hd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hz))]
  refine hdWint.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1:ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  exact hne ((heq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)
theorem intervalDomainUEnergyIntegrandDeriv_continuousOn_closedSlab
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ δ : ℝ} (hδ : 0 < δ)
    (hslab : Set.Icc (τ - δ) (τ + δ) ⊆ Set.Ioo (0 : ℝ) (min T₁ T₂)) :
    ContinuousOn
      (Function.uncurry (intervalDomainUEnergyIntegrandDeriv u₁ u₂))
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  have _ := hδ
  classical
  -- conjunct (9): joint continuity of the solution fields on `Ioo 0 Tⱼ ×ˢ Icc 0 1`.
  have hfield₁ := (hsol₁.regularity.2.2.2.2.2.2).1
  have hfield₂ := (hsol₂.regularity.2.2.2.2.2.2).1
  -- conjunct (8): joint continuity of the `∂ₜ` fields on `Ioo 0 Tⱼ ×ˢ Icc 0 1`.
  have hdt₁ := (hsol₁.regularity.2.2.2.2.2.1).1
  have hdt₂ := (hsol₂.regularity.2.2.2.2.2.1).1
  -- the slab is `⊆ Ioo 0 Tⱼ ×ˢ Icc 0 1` for each `j`.
  have hsub₁ : Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1
      ⊆ Set.Ioo (0:ℝ) T₁ ×ˢ Set.Icc (0:ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨(hslab hs).1, lt_of_lt_of_le (hslab hs).2 (min_le_left _ _)⟩, hy⟩
  have hsub₂ : Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1
      ⊆ Set.Ioo (0:ℝ) T₂ ×ˢ Set.Icc (0:ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨(hslab hs).1, lt_of_lt_of_le (hslab hs).2 (min_le_right _ _)⟩, hy⟩
  -- continuity of the solution field difference factor `A(s,y) = lift(u₁s−u₂s)y`.
  have hA : ContinuousOn (fun q : ℝ × ℝ =>
      intervalDomainLift (fun x => u₁ q.1 x - u₂ q.1 x) q.2)
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => intervalDomainLift (u₁ q.1) q.2)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hfield₁.mono hsub₁
    have h2 : ContinuousOn (fun q : ℝ × ℝ => intervalDomainLift (u₂ q.1) q.2)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hfield₂.mono hsub₂
    refine (h1.sub h2).congr (fun q hq => ?_)
    exact intervalDomainLift_uDiff_eq u₁ u₂ q.1 q.2
  -- continuity of the `∂ₛ` difference factor `B(s,y) = ∂ₛ(lift(u₁s−u₂s)y)`.
  have hB : ContinuousOn (fun q : ℝ × ℝ =>
      deriv (fun r => intervalDomainLift (fun x => u₁ r x - u₂ r x) q.2) q.1)
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ =>
        deriv (fun r => intervalDomainLift (u₁ r) q.2) q.1)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hdt₁.mono hsub₁
    have h2 : ContinuousOn (fun q : ℝ × ℝ =>
        deriv (fun r => intervalDomainLift (u₂ r) q.2) q.1)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hdt₂.mono hsub₂
    refine (h1.sub h2).congr (fun q hq => ?_)
    obtain ⟨hs, hy⟩ := hq
    -- `∂ₛ(lift(u₁−u₂)y) = ∂ₛ lift(u₁)y − ∂ₛ lift(u₂)y` at interior times.
    have hsIoo₁ : q.1 ∈ Set.Ioo (0:ℝ) T₁ := (hsub₁ ⟨hs, hy⟩).1
    have hsIoo₂ : q.1 ∈ Set.Ioo (0:ℝ) T₂ := (hsub₂ ⟨hs, hy⟩).1
    by_cases hyIcc : q.2 ∈ Set.Icc (0:ℝ) 1
    · set x : intervalDomainPoint := ⟨q.2, hyIcc⟩ with hx
      have heq : (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2)
          = fun r => u₁ r x - u₂ r x := by
        funext r; simp [intervalDomainLift, hyIcc, hx]
      have heq1 : (fun r => intervalDomainLift (u₁ r) q.2) = fun r => u₁ r x := by
        funext r; simp [intervalDomainLift, hyIcc, hx]
      have heq2 : (fun r => intervalDomainLift (u₂ r) q.2) = fun r => u₂ r x := by
        funext r; simp [intervalDomainLift, hyIcc, hx]
      -- differentiability of the time slices at `x`: conjunct (4) is now
      -- UNCONDITIONAL in `x` (closed-domain time `C¹`), so it covers the open
      -- interior AND the two Neumann endpoints `{0,1}` directly — no separate
      -- boundary hypothesis is needed.
      have hdd : DifferentiableAt ℝ (fun r => u₁ r x) q.1
          ∧ DifferentiableAt ℝ (fun r => u₂ r x) q.1 :=
        ⟨(hsol₁.regularity.2.1 x q.1 hsIoo₁).1.1,
          (hsol₂.regularity.2.1 x q.1 hsIoo₂).1.1⟩
      -- the slices, as functions of `r`, are `u₁ · x − u₂ · x` etc; use `HasDerivAt`.
      have hH1 : HasDerivAt (fun r => intervalDomainLift (u₁ r) q.2)
          (deriv (fun r => u₁ r x) q.1) q.1 := by
        rw [heq1]; exact hdd.1.hasDerivAt
      have hH2 : HasDerivAt (fun r => intervalDomainLift (u₂ r) q.2)
          (deriv (fun r => u₂ r x) q.1) q.1 := by
        rw [heq2]; exact hdd.2.hasDerivAt
      have hHd : HasDerivAt (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2)
          (deriv (fun r => u₁ r x) q.1 - deriv (fun r => u₂ r x) q.1) q.1 := by
        rw [heq]; exact (hdd.1.hasDerivAt).sub (hdd.2.hasDerivAt)
      change deriv (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2) q.1
        = deriv (fun r => intervalDomainLift (u₁ r) q.2) q.1
          - deriv (fun r => intervalDomainLift (u₂ r) q.2) q.1
      rw [hHd.deriv, hH1.deriv, hH2.deriv]
    · -- `y ∉ [0,1]`: every lift is `0`, so all three derivatives are `0`.
      have hz : ∀ (u : ℝ → intervalDomainPoint → ℝ),
          (fun r => intervalDomainLift (u r) q.2) = fun _ => (0:ℝ) := by
        intro u; funext r; simp [intervalDomainLift, hyIcc]
      have hzd : (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2)
          = fun _ => (0:ℝ) := by funext r; simp [intervalDomainLift, hyIcc]
      change deriv (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2) q.1
        = deriv (fun r => intervalDomainLift (u₁ r) q.2) q.1
          - deriv (fun r => intervalDomainLift (u₂ r) q.2) q.1
      rw [hzd, hz u₁, hz u₂]; simp
  -- the integrand-deriv is `2·A·B`.
  have hform : Function.uncurry (intervalDomainUEnergyIntegrandDeriv u₁ u₂)
      = fun q : ℝ × ℝ => 2 * (intervalDomainLift (fun x => u₁ q.1 x - u₂ q.1 x) q.2)
          * deriv (fun r => intervalDomainLift (fun x => u₁ r x - u₂ r x) q.2) q.1 := by
    funext q; obtain ⟨s, y⟩ := q; rfl
  rw [hform]
  exact (continuousOn_const.mul hA).mul hB
end
end Chemotaxis.Paper2
end


