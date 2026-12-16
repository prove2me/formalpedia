-- Prove2me | Definitions.hex_27.hex_4b.Def_Chemotaxis_PDE_Interval_MoserDxJointContinuity
-- name    : Chemotaxis_PDE_Interval_MoserDxJointContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:03.456605+00:00
-- url     : https://prove2.me/theorems/274b3c99-2f53-5c73-8fcc-f3971ce59dff
-- title:
--   Joint continuity of spatial derivatives on the Neumann interval
-- statement:
--   These auxiliary facts concern a classical parabolic–elliptic chemotaxis solution $(u,v)$ on $[0,1]$ at times $0<t<T$. A continuous real-valued function on $[a,b]\times[0,1]$ admits a continuous extension to $\mathbb R^2$ that agrees with it on the rectangle. If $F$ is jointly continuous on $(0,T)\times[0,1]$, then $(t,x)\mapsto\int_0^x F(t,s)\,ds$ is jointly continuous there. For the solution, write $E=\mu v-\nu u$ for the elliptic source, $R=u(a-bu)$ for the logistic source and $J=uv_x/(1+v)^\beta$ for the chemotactic flux. The interval Laplacians satisfy $v_{xx}=E$ and $u_{xx}=u_t+\chi\partial_xJ-R$ for $0<t<T$ and $0<x<1$, with the elliptic identity also stated for the ordinary second derivative of the lifted function. At each such time the lifted derivatives satisfy $u_x(t,0)=v_x(t,0)=0$. The derivatives of $u$ taken within $[0,1]$ vanish at both endpoints. The sources $E$ and $R$, their spatial primitives from $0$, the corresponding primitive of $u_t$, and the flux $J$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   For every $0<t<T$ and $0\le x\le1$, the primitive of the lifted second derivative of $u$ equals $u_x(t,x)$, and the primitive of the chemotactic divergence equals $J(t,x)$. The resulting identities for the lifted derivatives are
--   $$
--   \begin{aligned}
--   v_x(t,x)&=\int_0^x E(t,s)\,ds,\\
--   u_x(t,x)&=\int_0^x u_t(t,s)\,ds+\chi J(t,x)-\int_0^x R(t,s)\,ds.
--   \end{aligned}
--   $$
--
--   These identities make joint continuity of $u_x$ and $v_x$ available on the entire spatial interval at positive interior times, including the Neumann endpoints.
-- source:
--   Chemotaxis/PDE/Interval/MoserDxJointContinuity.lean, lines 32-869, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_37.Def_Chemotaxis_Paper2_IntervalDomainL2PDEIntegral
import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open MeasureTheory
open scoped Topology
noncomputable section
/-- A Tietze-extension wrapper for real-valued functions that are continuous on
a closed rectangle. -/
lemma exists_continuous_extension_of_continuousOn_Icc_prod
    {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ g : C(ℝ × ℝ, ℝ),
      ∀ z ∈ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1), g z = f z := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hKclosed : IsClosed K := isClosed_Icc.prod isClosed_Icc
  let fK : C(K, ℝ) := ⟨fun z : K => f z, by
    exact hf.comp_continuous continuous_subtype_val (fun z => z.2)⟩
  rcases ContinuousMap.exists_restrict_eq (s := K) hKclosed fK with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  intro z hz
  exact congrArg (fun H : C(K, ℝ) => H ⟨z, hz⟩) hg
/-- Closed-spatial-slab parametric primitive continuity from slab
`ContinuousOn`.

This is the local replacement for Mathlib's global
`intervalIntegral.continuous_parametric_primitive_of_continuous`: around each
`(t₀,x₀) ∈ (0,T) × [0,1]`, extend the integrand from a closed time rectangle
`[a,b] × [0,1]` to a globally continuous function by Tietze, then use the
global primitive theorem. -/
lemma continuousOn_parametric_primitive_of_continuousOn_Ioo_Icc
    {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn
      (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..z.2, f (z.1, s))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro z hz
  rcases z with ⟨t0, x0⟩
  rcases hz with ⟨ht0, hx0⟩
  rcases exists_between ht0.1 with ⟨a, h0a, hat0⟩
  rcases exists_between ht0.2 with ⟨b, ht0b, hbT⟩
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hKsub : K ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨⟨lt_of_lt_of_le h0a hy.1.1, lt_of_le_of_lt hy.1.2 hbT⟩, hy.2⟩
  have hfK : ContinuousOn f K := hf.mono hKsub
  rcases exists_continuous_extension_of_continuousOn_Icc_prod
      (a := a) (b := b) hfK with ⟨g, hg⟩
  let F : ℝ → ℝ → ℝ := fun t x => g (t, x)
  have hFcont : Continuous (Function.uncurry F) := by
    have hsimpa := g.continuous
    simp only [F] at hsimpa ⊢; exact hsimpa
  have hprim :
      Continuous fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..z.2, F z.1 s :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (f := F) (a₀ := (0 : ℝ)) hFcont
  refine hprim.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hN : (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 (t0, x0) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hat0, ht0b⟩, trivial⟩
    have hN' : (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) ∈
        𝓝[Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1] (t0, x0) :=
      mem_nhdsWithin_of_mem_nhds hN
    filter_upwards [hN', self_mem_nhdsWithin] with y hyN hyslab
    apply intervalIntegral.integral_congr
    intro s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc (a₁ := (0 : ℝ)) (b₁ := y.2)
        (by norm_num) hyslab.2 hs
    have hmemK : (y.1, s) ∈ K :=
      ⟨⟨hyN.1.1.le, hyN.1.2.le⟩, hs01⟩
    exact (hg (y.1, s) hmemK).symm
  · apply intervalIntegral.integral_congr
    intro s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc (a₁ := (0 : ℝ)) (b₁ := x0)
        (by norm_num) hx0 hs
    have hmemK : (t0, s) ∈ K :=
      ⟨⟨hat0.le, ht0b.le⟩, hs01⟩
    exact (hg (t0, s) hmemK).symm
/-- The elliptic `v` equation, solved pointwise for the interval-domain
Laplian. -/
theorem intervalDomain_laplacian_v_eq_reaction
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ} {x : intervalDomain.Point}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ intervalDomain.inside) :
    intervalDomain.laplacian (v t) x =
      params.μ * v t x - params.ν * (u t x) ^ params.γ := by
  have hpde := hsol.pde_v ht0 htT hx
  linarith
/-- The same `v`-equation written for the real lift on interior spatial
points. -/
theorem intervalDomain_v_xx_eq_reaction_lift
    {params : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (fun y : ℝ => deriv (intervalDomainLift (v t)) y) x =
      params.μ * intervalDomainLift (v t) x -
        params.ν * (intervalDomainLift (u t) x) ^ params.γ := by
  let X : intervalDomain.Point := ⟨x, ⟨hx0.le, hx1.le⟩⟩
  have hXin : X ∈ intervalDomain.inside := by
    change (X.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    exact ⟨hx0, hx1⟩
  have hL :
      intervalDomain.laplacian (v t) X =
        params.μ * v t X - params.ν * (u t X) ^ params.γ :=
    intervalDomain_laplacian_v_eq_reaction hsol ht0 htT hXin
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  simpa [intervalDomain, intervalDomainLaplacian, intervalDomainLift, hxIcc, X]
    using hL
/-- The parabolic `u` equation, solved pointwise for the interval-domain
Laplacian. -/
theorem intervalDomain_laplacian_u_eq_time_chem_logistic
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ} {x : intervalDomain.Point}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ intervalDomain.inside) :
    intervalDomain.laplacian (u t) x =
      intervalDomain.timeDeriv u t x
        + params.χ₀ * intervalDomain.chemotaxisDiv params (u t) (v t) x
        - u t x * (params.a - params.b * (u t x) ^ params.α) := by
  have hpde := hsol.pde_u ht0 htT hx
  linarith
/-- Left Neumann value for the lifted `u` derivative, as stored in
`intervalDomainClassicalRegularity`. -/
theorem intervalDomain_dx_u_left_neumann
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    deriv (intervalDomainLift (u t)) 0 = 0 := by
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  exact (hreg.2.2.2.2.1 t ht).1.2.1
/-- Left Neumann value for the lifted `v` derivative, as stored in
`intervalDomainClassicalRegularity`. -/
theorem intervalDomain_dx_v_left_neumann
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    deriv (intervalDomainLift (v t)) 0 = 0 := by
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  exact (hreg.2.2.2.2.1 t ht).2.2.1
/-- Closed-slab joint continuity of the elliptic source obtained from the
`v`-equation.  This is the continuous integrand whose primitive should give
joint continuity of `∂ₓ v`. -/
theorem intervalDomain_v_xx_reaction_jointContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          params.μ * intervalDomainLift (v t) x -
            params.ν * (intervalDomainLift (u t) x) ^ params.γ))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  have hu_cont :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.2.1
  have hv_cont :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.2.2
  have hu_pos :
      ∀ z ∈ (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1),
        0 <
          Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z := by
    intro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    simp only [Function.uncurry_apply_pair]
    exact (hsol.u_pos_prime ht.1 ht.2).trans_eq
      (intervalDomainLift_apply_of_mem (u t) hx).symm
  have hupow :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z) ^ params.γ)
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
    exact hu_cont.rpow_const
      (fun z hz => Or.inl (ne_of_gt (hu_pos z hz)))
  have hsimpa := (hv_cont.const_mul params.μ).sub (hupow.const_mul params.ν)
  simp only [Function.uncurry] at hsimpa ⊢; exact hsimpa
/-- Closed-slab joint continuity of the logistic source in the integrated
`u_x` identity. -/
theorem intervalDomain_u_logistic_jointContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          intervalDomainLift (u t) x *
            (params.a - params.b * (intervalDomainLift (u t) x) ^ params.α)))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  have hu_cont :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.2.1
  have hu_pos :
      ∀ z ∈ (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1),
        0 <
          Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z := by
    intro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    simp only [Function.uncurry_apply_pair]
    exact (hsol.u_pos_prime ht.1 ht.2).trans_eq
      (intervalDomainLift_apply_of_mem (u t) hx).symm
  have hupow :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x) z) ^ params.α)
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
    exact hu_cont.rpow_const
      (fun z hz => Or.inl (ne_of_gt (hu_pos z hz)))
  have hsimpa := hu_cont.mul
    ((continuousOn_const (c := params.a)).sub (hupow.const_mul params.b))
  refine hsimpa.congr (fun z _ => ?_)
  simp [Function.uncurry]
/-- Joint continuity of the variable-upper-limit primitive of the elliptic
`v`-source.  This is the continuous expression expected to equal `∂ₓv` after
the FTC + Neumann step. -/
theorem intervalDomain_v_x_reactionPrimitive_jointContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (fun z : ℝ × ℝ =>
        ∫ s in (0 : ℝ)..z.2,
          params.μ * intervalDomainLift (v z.1) s -
            params.ν * (intervalDomainLift (u z.1) s) ^ params.γ)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  exact continuousOn_parametric_primitive_of_continuousOn_Ioo_Icc
    (intervalDomain_v_xx_reaction_jointContinuous hsol)
/-- Joint continuity of the variable-upper-limit primitive of the logistic
source in the integrated `u_x` identity. -/
theorem intervalDomain_u_logisticPrimitive_jointContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (fun z : ℝ × ℝ =>
        ∫ s in (0 : ℝ)..z.2,
          intervalDomainLift (u z.1) s *
            (params.a - params.b * (intervalDomainLift (u z.1) s) ^ params.α))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  exact continuousOn_parametric_primitive_of_continuousOn_Ioo_Icc
    (intervalDomain_u_logistic_jointContinuous hsol)
/-- Pointwise FTC bridge from the elliptic `v` equation and the left Neumann
condition: on the closed spatial interval, `v_x` is the primitive of the
reaction source. -/
theorem intervalDomain_dx_v_eq_reactionPrimitive
    {params : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x =
      ∫ s in (0 : ℝ)..x,
        params.μ * intervalDomainLift (v t) s -
          params.ν * (intervalDomainLift (u t) s) ^ params.γ := by
  classical
  rcases hx with ⟨hx0, hx1⟩
  by_cases hx_eq0 : x = 0
  · subst x
    simp [intervalDomain_dx_v_left_neumann hsol ht]
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_eq0)
  let R : ℝ → ℝ := fun s =>
    params.μ * intervalDomainLift (v t) s -
      params.ν * (intervalDomainLift (u t) s) ^ params.γ
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  have hC2v : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Set.Ioo (0 : ℝ) 1) :=
    (hreg.1 t ht).2
  have hDvC1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift (v t))) (Set.Ioo (0 : ℝ) 1) :=
    hC2v.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hderiv :
      ∀ y ∈ Set.Ioo (0 : ℝ) x,
        HasDerivAt (fun z : ℝ => deriv (intervalDomainLift (v t)) z) (R y) y := by
    intro y hy
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hy.1, lt_of_lt_of_le hy.2 hx1⟩
    have hdiff :
        DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y :=
      (hDvC1.differentiableOn (by norm_num)).differentiableAt
        (IsOpen.mem_nhds isOpen_Ioo hy01)
    have hxx :
        deriv (fun z : ℝ => deriv (intervalDomainLift (v t)) z) y = R y := by
      simpa [R] using
        intervalDomain_v_xx_eq_reaction_lift hsol ht.1 ht.2 hy.1
          (lt_of_lt_of_le hy.2 hx1)
    simpa [hxx] using hdiff.hasDerivAt
  have hRint : IntervalIntegrable R volume (0 : ℝ) x := by
    have hsrc := intervalDomain_v_xx_reaction_jointContinuous (params := params)
      (T := T) (u := u) (v := v) hsol
    have hmap : ContinuousOn (fun s : ℝ => (t, s)) (Set.Icc (0 : ℝ) x) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hslice : ContinuousOn R (Set.Icc (0 : ℝ) x) := by
      refine (hsrc.comp hmap ?_)
      intro s hs
      exact ⟨ht, ⟨hs.1, le_trans hs.2 hx1⟩⟩
    exact hslice.intervalIntegrable_of_Icc hxpos.le
  have hleft_tendsto :
      Filter.Tendsto (fun z : ℝ => deriv (intervalDomainLift (v t)) z)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv (intervalDomainLift (v t)) 0)) := by
    have hleft := (hreg.2.2.2.1 t ht).2.1
    have h0 := intervalDomain_dx_v_left_neumann hsol ht
    simpa [h0] using hleft
  have hright_tendsto :
      Filter.Tendsto (fun z : ℝ => deriv (intervalDomainLift (v t)) z)
        (𝓝[<] x) (𝓝 (deriv (intervalDomainLift (v t)) x)) := by
    by_cases hxlt : x < 1
    · have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hxlt⟩
      have hdiff :
          DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) x :=
        (hDvC1.differentiableOn (by norm_num)).differentiableAt
          (IsOpen.mem_nhds isOpen_Ioo hx01)
      exact hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hx_eq1 : x = 1 := le_antisymm hx1 (le_of_not_gt hxlt)
      subst x
      have hright := (hreg.2.2.2.1 t ht).2.2
      have h1 : deriv (intervalDomainLift (v t)) 1 = 0 :=
        (hreg.2.2.2.2.1 t ht).2.2.2
      simpa [h1] using hright
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := fun z : ℝ => deriv (intervalDomainLift (v t)) z)
      (f' := R) hxpos hderiv hRint hleft_tendsto hright_tendsto
  have h0 := intervalDomain_dx_v_left_neumann hsol ht
  rw [h0, sub_zero] at hFTC
  exact hFTC.symm
/-- Joint continuity of the lifted spatial derivative `v_x` on
`(0,T) × [0,1]`, obtained by transferring continuity from the already-proved
reaction primitive. -/
theorem intervalDomain_dx_v_jointlyContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) => deriv (intervalDomainLift (v t)) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine ContinuousOn.congr
    (intervalDomain_v_x_reactionPrimitive_jointContinuous (params := params)
      (T := T) (u := u) (v := v) hsol) ?_
  intro z hz
  rcases z with ⟨t, x⟩
  exact intervalDomain_dx_v_eq_reactionPrimitive (params := params)
    (T := T) (u := u) (v := v) hsol hz.1 hz.2
/-- Joint continuity of the variable-upper-limit primitive of the closed-slab
time derivative field in the integrated `u_x` identity. -/
theorem intervalDomain_u_timeDeriv_primitive_jointContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (fun z : ℝ × ℝ =>
        ∫ s in (0 : ℝ)..z.2,
          deriv (fun r : ℝ => intervalDomainLift (u r) s) z.1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  exact continuousOn_parametric_primitive_of_continuousOn_Ioo_Icc
    (by
      simpa [Function.uncurry] using hreg.2.2.2.2.2.1.1)
/-- Closed-slab joint continuity of the chemotactic flux
`u v_x / (1 + v)^β`. -/
theorem intervalDomain_chemotaxis_flux_jointContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (fun z : ℝ × ℝ =>
        intervalDomainLift (u z.1) z.2 *
          deriv (intervalDomainLift (v z.1)) z.2 /
            (1 + intervalDomainLift (v z.1) z.2) ^ params.β)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  have hu_cont :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.2.1
  have hv_cont :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.2.2
  have hvx_cont :
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => deriv (intervalDomainLift (v t)) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    intervalDomain_dx_v_jointlyContinuous (params := params)
      (T := T) (u := u) (v := v) hsol
  have hbase_cont :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          1 +
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z)
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add hv_cont
  have hbase_pos :
      ∀ z ∈ (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1),
        0 <
          1 +
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z := by
    intro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    simp only [Function.uncurry_apply_pair]
    have hv_nonneg : 0 ≤ v t ⟨x, hx⟩ :=
      hsol.v_nonneg ht.1 ht.2
    have hv_eq := intervalDomainLift_apply_of_mem (v t) hx
    linarith
  have hden_cont :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (1 +
            Function.uncurry
              (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^
            params.β)
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hbase_cont.rpow_const
      (fun z hz => Or.inl (ne_of_gt (hbase_pos z hz)))
  have hden_ne :
      ∀ z ∈ (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1),
        (1 +
          Function.uncurry
            (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x) z) ^
            params.β ≠ 0 := by
    intro z hz
    exact ne_of_gt (Real.rpow_pos_of_pos (hbase_pos z hz) _)
  have hsimpa := (hu_cont.mul hvx_cont).div hden_cont hden_ne
  simp only [Function.uncurry] at hsimpa ⊢; exact hsimpa
/-- The closed-interval representative of `u_x` has zero left endpoint value. -/
theorem intervalDomain_dxWithin_u_left_neumann
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
  let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  have hbd : X0 ∈ intervalDomain.boundary := by
    change (X0.1 : ℝ) = 0 ∨ (X0.1 : ℝ) = 1
    left
    rfl
  have hN := (hsol.neumann ht.1 ht.2 hbd).1
  have hnormal :
      derivWithin (intervalDomainLift (u t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
    simpa [intervalDomain, intervalDomainNormalDeriv, X0] using hN
  have hsets :
      (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
    apply propext
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, le_of_lt hy⟩
  rwa [derivWithin_congr_set hsets]
/-- The closed-interval representative of `u_x` has zero right endpoint value. -/
theorem intervalDomain_dxWithin_u_right_neumann
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
  let X1 : intervalDomain.Point := ⟨1, ⟨by norm_num, le_rfl⟩⟩
  have hbd : X1 ∈ intervalDomain.boundary := by
    change (X1.1 : ℝ) = 0 ∨ (X1.1 : ℝ) = 1
    right
    rfl
  have hN := (hsol.neumann ht.1 ht.2 hbd).1
  have hnormal :
      derivWithin (intervalDomainLift (u t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
    simpa [intervalDomain, intervalDomainNormalDeriv, X1] using hN
  have hsets :
      (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
    apply propext
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨le_of_lt hy, h⟩
  rwa [derivWithin_congr_set hsets]
/-- Pointwise FTC bridge: on the closed spatial interval, `u_x` is the
primitive of the lifted second spatial derivative. -/
theorem intervalDomain_dx_u_eq_laplacianPrimitive
    {params : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (u t)) x =
      ∫ s in (0 : ℝ)..x,
        deriv (fun y : ℝ => deriv (intervalDomainLift (u t)) y) s := by
  classical
  rcases hx with ⟨hx0, hx1⟩
  by_cases hx_eq0 : x = 0
  · subst x
    simp [intervalDomain_dx_u_left_neumann hsol ht]
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_eq0)
  let W : ℝ → ℝ :=
    fun y => derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) y
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  have hC2u : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1
  have hWc1 : ContDiffOn ℝ 1 W (Set.Icc (0 : ℝ) 1) := by
    simpa [W] using
      hC2u.derivWithin (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num))
        (by norm_num)
  have hWc1_x : ContDiffOn ℝ 1 W (Set.Icc (0 : ℝ) x) :=
    hWc1.mono (by
      intro y hy
      exact ⟨hy.1, le_trans hy.2 hx1⟩)
  have hW_cont : ContinuousOn W (Set.Icc (0 : ℝ) x) :=
    hWc1_x.continuousOn
  have hW_deriv :
      ∀ y ∈ Set.Ioo (0 : ℝ) x, HasDerivAt W (deriv W y) y := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) x := ⟨hy.1.le, hy.2.le⟩
    have hdiff : DifferentiableAt ℝ W y :=
      ((hWc1_x y hyIcc).contDiffAt (Icc_mem_nhds hy.1 hy.2)).differentiableAt
        one_ne_zero
    exact hdiff.hasDerivAt
  have hW_derivWithin_cont :
      ContinuousOn (derivWithin W (Set.Icc (0 : ℝ) x)) (Set.Icc (0 : ℝ) x) :=
    (hWc1_x.derivWithin (m := 0) (uniqueDiffOn_Icc hxpos) (by norm_num)).continuousOn
  have hW_derivWithin_int :
      IntervalIntegrable (derivWithin W (Set.Icc (0 : ℝ) x)) volume (0 : ℝ) x :=
    hW_derivWithin_cont.intervalIntegrable_of_Icc hxpos.le
  have hW_deriv_int : IntervalIntegrable (deriv W) volume (0 : ℝ) x := by
    refine hW_derivWithin_int.congr_ae ?_
    simp only [Set.uIoc_of_le hxpos.le]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with y hy
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  have hFTC :
      ∫ s in (0 : ℝ)..x, deriv W s = W x - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxpos.le hW_cont
      hW_deriv hW_deriv_int
  have hcongr :
      (∫ s in (0 : ℝ)..x,
          deriv (fun y : ℝ => deriv (intervalDomainLift (u t)) y) s)
        = ∫ s in (0 : ℝ)..x, deriv W s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_uIoc_iff]
    constructor
    · filter_upwards [(Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := x) :
          Set.Ioo (0 : ℝ) x =ᶠ[ae volume] Set.Ioc (0 : ℝ) x)]
        with y hyEq hyIoc
      have hy : y ∈ Set.Ioo (0 : ℝ) x := by
        exact Eq.mpr hyEq hyIoc
      have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_lt_of_le hy.2 hx1⟩
      have hWev :
          W =ᶠ[𝓝 y] fun z : ℝ => deriv (intervalDomainLift (u t)) z := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy01] with z hz
        have hzsets : Set.Icc (0 : ℝ) 1 ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
        simp [W, derivWithin_of_mem_nhds hzsets]
      exact (hWev.deriv_eq).symm
    · filter_upwards with y hy
      have hyfalse : False := by
        rcases hy with ⟨hyx, hy0⟩
        linarith
      exact False.elim hyfalse
  have hW0 : W 0 = 0 := by
    simpa [W] using intervalDomain_dxWithin_u_left_neumann
      (params := params) (T := T) (u := u) (v := v) hsol ht
  have hWx : W x = deriv (intervalDomainLift (u t)) x := by
    by_cases hx_eq1 : x = 1
    · subst x
      have hW1 : W 1 = 0 := by
        simpa [W] using intervalDomain_dxWithin_u_right_neumann
          (params := params) (T := T) (u := u) (v := v) hsol ht
      have hD1 : deriv (intervalDomainLift (u t)) 1 = 0 :=
        (hreg.2.2.2.2.1 t ht).1.2.2
      simp [hW1, hD1]
    · have hxlt : x < 1 := lt_of_le_of_ne hx1 hx_eq1
      have hsets : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hxpos hxlt
      simp [W, derivWithin_of_mem_nhds hsets]
  rw [hcongr, hFTC, hWx, hW0, sub_zero]
/-- The chemotaxis divergence primitive is the chemotactic flux, using the left
Neumann endpoint value. -/
theorem intervalDomain_chemotaxisDiv_primitive_eq_flux
    {params : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..x,
        intervalDomainLift (intervalDomain.chemotaxisDiv params (u t) (v t)) s)
      = intervalFlux params (u t) (v t) x := by
  classical
  rcases hx with ⟨hx0, hx1⟩
  let F : ℝ → ℝ := intervalFlux params (u t) (v t)
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) x) := by
    exact (flux_contDiffOn_Icc (p := params) (T := T) (u := u) (v := v)
      hsol ht).continuousOn.mono (Set.Icc_subset_Icc le_rfl hx1)
  have hFderiv : ∀ y ∈ Set.Ioo (0 : ℝ) x, HasDerivAt F (deriv F y) y := by
    intro y hy
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_lt_of_le hy.2 hx1⟩
    have hdiff : DifferentiableAt ℝ F y :=
      ((flux_contDiffOn_Ioo_of_solution (p := params) (T := T) (u := u) (v := v)
          hsol ht).differentiableOn (by norm_num)).differentiableAt
        (IsOpen.mem_nhds isOpen_Ioo hy01)
    exact hdiff.hasDerivAt
  have hFderivInt : IntervalIntegrable (deriv F) volume (0 : ℝ) x := by
    have hfull : IntervalIntegrable (deriv F) volume (0 : ℝ) 1 := by
      simpa [F] using solution_deriv_flux_intervalIntegrable
        (p := params) (T := T) (u := u) (v := v) hsol ht
    exact hfull.mono_set (Set.uIcc_subset_uIcc
      (show (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 by simp)
      (show x ∈ Set.uIcc (0 : ℝ) 1 by
        simpa [Set.uIcc_of_le zero_le_one] using ⟨hx0, hx1⟩))
  have hFTC : (∫ s in (0 : ℝ)..x, deriv F s) = F x - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hFcont hFderiv hFderivInt
  have hchem :
      (∫ s in (0 : ℝ)..x,
          intervalDomainLift (intervalDomain.chemotaxisDiv params (u t) (v t)) s)
        = ∫ s in (0 : ℝ)..x, deriv F s := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro y hyu
    rw [Set.uIoc_of_le hx0] at hyu
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hyu.1.le, le_trans hyu.2 hx1⟩
    have hleft :
        intervalDomainLift (intervalDomain.chemotaxisDiv params (u t) (v t)) y =
          intervalDomainChemotaxisDiv params (u t) (v t) ⟨y, hyIcc⟩ := by
      simp [intervalDomain, intervalDomainLift, hyIcc]
    rw [hleft]
    unfold intervalDomainChemotaxisDiv
    change deriv (intervalFlux params (u t) (v t)) y = deriv F y
    simp [F]
  have hF0 : F 0 = 0 := by
    simpa [F] using (flux_endpoint_zero (p := params) (T := T) (u := u) (v := v)
      hsol ht).1
  rw [hchem, hFTC, hF0, sub_zero]
/-- Pointwise integrated `u_x` identity in time/flux/logistic form. -/
theorem intervalDomain_dx_u_eq_time_flux_logisticPrimitive
    {params : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (u t)) x =
      (∫ s in (0 : ℝ)..x,
        deriv (fun r : ℝ => intervalDomainLift (u r) s) t)
      + params.χ₀ * intervalFlux params (u t) (v t) x
      - (∫ s in (0 : ℝ)..x,
        intervalDomainLift (u t) s *
          (params.a - params.b * (intervalDomainLift (u t) s) ^ params.α)) := by
  classical
  rcases hx with ⟨hx0, hx1⟩
  let A : ℝ → ℝ := fun s => deriv (fun r : ℝ => intervalDomainLift (u r) s) t
  let C : ℝ → ℝ := fun s =>
    intervalDomainLift (intervalDomain.chemotaxisDiv params (u t) (v t)) s
  let L : ℝ → ℝ := fun s =>
    intervalDomainLift (u t) s *
      (params.a - params.b * (intervalDomainLift (u t) s) ^ params.α)
  have hdx := intervalDomain_dx_u_eq_laplacianPrimitive
    (params := params) (T := T) (u := u) (v := v) hsol ht ⟨hx0, hx1⟩
  have hreg := hsol.regularity
  change intervalDomainClassicalRegularity T u v at hreg
  have hAint : IntervalIntegrable A volume (0 : ℝ) x := by
    have hsrc : ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
      hreg.2.2.2.2.2.1.1
    have hmap : ContinuousOn (fun s : ℝ => (t, s)) (Set.Icc (0 : ℝ) x) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hslice : ContinuousOn A (Set.Icc (0 : ℝ) x) := by
      refine (hsrc.comp hmap ?_)
      intro s hs
      exact ⟨ht, ⟨hs.1, le_trans hs.2 hx1⟩⟩
    exact hslice.intervalIntegrable_of_Icc hx0
  have hCint : IntervalIntegrable C volume (0 : ℝ) x := by
    have hfull := intervalDomainLift_chemDiv_intervalIntegrable_of_regularity
      (params := params) (T := T) (t := t) (u := u) (v := v) hsol ht.1 ht.2
    exact hfull.mono_set (Set.uIcc_subset_uIcc
      (show (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 by simp)
      (show x ∈ Set.uIcc (0 : ℝ) 1 by
        simpa [Set.uIcc_of_le zero_le_one] using ⟨hx0, hx1⟩))
  have hLint : IntervalIntegrable L volume (0 : ℝ) x := by
    have hsrc := intervalDomain_u_logistic_jointContinuous
      (params := params) (T := T) (u := u) (v := v) hsol
    have hmap : ContinuousOn (fun s : ℝ => (t, s)) (Set.Icc (0 : ℝ) x) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hslice : ContinuousOn L (Set.Icc (0 : ℝ) x) := by
      refine (hsrc.comp hmap ?_)
      intro s hs
      exact ⟨ht, ⟨hs.1, le_trans hs.2 hx1⟩⟩
    exact hslice.intervalIntegrable_of_Icc hx0
  have hlap_congr :
      (∫ s in (0 : ℝ)..x,
        deriv (fun y : ℝ => deriv (intervalDomainLift (u t)) y) s)
        = ∫ s in (0 : ℝ)..x, A s + params.χ₀ * C s - L s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_uIoc_iff]
    constructor
    · filter_upwards [(Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := x) :
          Set.Ioo (0 : ℝ) x =ᶠ[ae volume] Set.Ioc (0 : ℝ) x)]
        with y hyEq hyIoc
      have hy : y ∈ Set.Ioo (0 : ℝ) x := Eq.mpr hyEq hyIoc
      have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_lt_of_le hy.2 hx1⟩
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy01
      let Y : intervalDomain.Point := ⟨y, hyIcc⟩
      have hYin : Y ∈ intervalDomain.inside := by
        change (Y.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        exact hy01
      have hpde := intervalDomain_laplacian_u_eq_time_chem_logistic
        (params := params) (T := T) (u := u) (v := v) (x := Y)
        hsol ht.1 ht.2 hYin
      have hlapY :
          deriv (fun y : ℝ => deriv (intervalDomainLift (u t)) y) y =
            intervalDomain.laplacian (u t) Y := by
        simp [intervalDomain, intervalDomainLaplacian, Y]
      have hAY : A y = intervalDomain.timeDeriv u t Y := by
        change deriv (fun r : ℝ => intervalDomainLift (u r) y) t =
          deriv (fun s : ℝ => u s Y) t
        apply congrArg (fun f : ℝ → ℝ => deriv f t)
        funext r
        change intervalDomainLift (u r) y = u r ⟨y, hyIcc⟩
        simp [intervalDomainLift, hyIcc]
      have hCY : C y = intervalDomain.chemotaxisDiv params (u t) (v t) Y := by
        change intervalDomainLift (intervalDomain.chemotaxisDiv params (u t) (v t)) y =
          intervalDomainChemotaxisDiv params (u t) (v t) ⟨y, hyIcc⟩
        simp [intervalDomain, intervalDomainLift, hyIcc]
      have hUY : intervalDomainLift (u t) y = u t Y := by
        change intervalDomainLift (u t) y = u t ⟨y, hyIcc⟩
        simp [intervalDomainLift, hyIcc]
      have hLY :
          L y = u t Y * (params.a - params.b * (u t Y) ^ params.α) := by
        simp [L, hUY]
      calc
        deriv (fun y : ℝ => deriv (intervalDomainLift (u t)) y) y
            = intervalDomain.laplacian (u t) Y := hlapY
        _ = intervalDomain.timeDeriv u t Y
              + params.χ₀ * intervalDomain.chemotaxisDiv params (u t) (v t) Y
              - u t Y * (params.a - params.b * (u t Y) ^ params.α) := hpde
        _ = A y + params.χ₀ * C y - L y := by rw [hAY, hCY, hLY]
    · filter_upwards with y hy
      have hyfalse : False := by
        rcases hy with ⟨hyx, hy0⟩
        linarith
      exact False.elim hyfalse
  have hsplit :
      (∫ s in (0 : ℝ)..x, A s + params.χ₀ * C s - L s)
        = (∫ s in (0 : ℝ)..x, A s)
          + params.χ₀ * (∫ s in (0 : ℝ)..x, C s)
          - (∫ s in (0 : ℝ)..x, L s) := by
    rw [intervalIntegral.integral_sub (hAint.add (hCint.const_mul params.χ₀)) hLint]
    rw [intervalIntegral.integral_add hAint (hCint.const_mul params.χ₀)]
    rw [intervalIntegral.integral_const_mul]
  have hchem := intervalDomain_chemotaxisDiv_primitive_eq_flux
    (params := params) (T := T) (u := u) (v := v) hsol ht ⟨hx0, hx1⟩
  rw [hdx, hlap_congr, hsplit]
  change (∫ s in (0 : ℝ)..x, A s) + params.χ₀ * (∫ s in (0 : ℝ)..x, C s) -
      (∫ s in (0 : ℝ)..x, L s) =
    (∫ s in (0 : ℝ)..x, A s) + params.χ₀ * intervalFlux params (u t) (v t) x -
      (∫ s in (0 : ℝ)..x, L s)
  rw [hchem]
/-- Joint continuity of the lifted spatial derivative `u_x` on
`(0,T) × [0,1]`. -/
theorem intervalDomain_dx_u_jointlyContinuous
    {params : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) => deriv (intervalDomainLift (u t)) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have htime := intervalDomain_u_timeDeriv_primitive_jointContinuous
    (params := params) (T := T) (u := u) (v := v) hsol
  have hflux := intervalDomain_chemotaxis_flux_jointContinuous
    (params := params) (T := T) (u := u) (v := v) hsol
  have hlog := intervalDomain_u_logisticPrimitive_jointContinuous
    (params := params) (T := T) (u := u) (v := v) hsol
  have hcomb :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          (∫ s in (0 : ℝ)..z.2,
            deriv (fun r : ℝ => intervalDomainLift (u r) s) z.1)
          + params.χ₀ *
              (intervalDomainLift (u z.1) z.2 *
                deriv (intervalDomainLift (v z.1)) z.2 /
                  (1 + intervalDomainLift (v z.1) z.2) ^ params.β)
          - (∫ s in (0 : ℝ)..z.2,
            intervalDomainLift (u z.1) s *
              (params.a - params.b * (intervalDomainLift (u z.1) s) ^ params.α)))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hsimpa := (htime.add (hflux.const_mul params.χ₀)).sub hlog
    exact hsimpa
  refine ContinuousOn.congr hcomb ?_
  intro z hz
  rcases z with ⟨t, x⟩
  simpa [Function.uncurry, intervalFlux] using
    intervalDomain_dx_u_eq_time_flux_logisticPrimitive
      (params := params) (T := T) (u := u) (v := v) hsol hz.1 hz.2
end
end Chemotaxis.PDE
end


