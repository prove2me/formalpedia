-- Prove2me | Definitions.hex_62.hex_81.Def_Chemotaxis_Paper2_IntervalTruncatedPositiveTimeGradientAtoms
-- name    : Chemotaxis_Paper2_IntervalTruncatedPositiveTimeGradientAtoms
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:40:26.894008+00:00
-- url     : https://prove2.me/theorems/62814e1f-3adc-585d-af14-2b8149dd1acf
-- title:
--   Positive-time gradient bounds and restart identities for truncated Picard iterates on the unit interval
-- statement:
--   Let $I=[0,1]$. For a function $g:I\to\mathbb R$ write $\tilde g:\mathbb R\to\mathbb R$ for its extension by zero outside $I$. The derivative $\tilde g'(x)$ is the ordinary derivative where it exists and is taken to be $0$ where $\tilde g$ is not differentiable, so that gradient bounds can be stated at every real point. Let $H_t$ be the full-kernel Neumann heat semigroup on $I$, acting on functions on $\mathbb R$. Let $K_g\ge 0$ be the fixed constant of the $L^\infty$ to $L^\infty$ gradient estimate for $H_t$. The interval measure is Lebesgue measure restricted to $I$, and integrability and measurability on $I$ refer to it.
--
--   Fix model parameters $p$, whose chemotactic sensitivity is $\chi_0$, and an initial datum $u_0:I\to\mathbb R$. The truncated conjugate Picard iterates are $U_0(t)=H_t\tilde u_0$ restricted to $I$, and $U_{n+1}(t)$ is obtained from $U_n$ by the truncated conjugate Duhamel map. Mild existence data for these iterates consist of a horizon $T>0$ and a radius $M>0$ such that $|\tilde u_0|\le M$ on $\mathbb R$ and $\tilde u_0$ is almost everywhere strongly measurable, together with further bounds for the iteration. In every statement below $U(n,s)$ is the iterate $U_n(s)$. The source of the iteration is
--   $$
--   q_n(s,y)=\ell_n(s,y)-\chi_0\,\partial_y\Phi_n(s,y),
--   $$
--   where $\ell_n(s,\cdot)$ is the truncated logistic reaction term of $U_n(s)$ and $\Phi_n(s,\cdot)$ is the truncated chemotactic flux of $U_n(s)$, both extended to $\mathbb R$. For a window $[a,h]$ the windowed source is $q_n^{a,h}(s,y)=q_n(s,y)$ if $a\le s\le h$ and $q_n^{a,h}(s,y)=0$ otherwise.
--
--   For nonnegative constants $A_L,A_F,B_F,G$, a number $M$ and times $0<a<\ell\le h$ the following quantities occur. The source bound, the window constants and the left-profile constants are
--   $$
--   S(G)=A_L+|\chi_0|\,(A_F+B_FG),\qquad
--   A_{\rm w}=\frac{K_gM}{\sqrt{\ell-a}}+2K_g\sqrt{h-a}\,(A_L+|\chi_0|A_F),\qquad
--   B_{\rm w}=2K_g\sqrt{h-a}\,|\chi_0|B_F,
--   $$
--   $$
--   L_0=A_L+|\chi_0|A_F,\quad \beta=|\chi_0|B_F,\quad C=K_gM,\quad \kappa=2\sqrt3,\quad b_L=2K_g\sqrt{\ell}\,\beta,
--   $$
--   $$
--   D=\frac{K_g\beta C\kappa+2K_g\sqrt{\ell}\,L_0}{1-b_L},\qquad P(t)=\frac{C}{\sqrt t}+D .
--   $$
--   The fixed gradient level on the window is $G_*=A_{\rm w}/(1-B_{\rm w})$ and the affine level is $A_{\rm w}+B_{\rm w}G$. No new objects are defined here. The statements are auxiliary facts about the iterates and the heat semigroup.
--
--   Elementary time facts. For $\tau>0$ one has $\tau^{-1/2}=1/\sqrt\tau$. For $r>0$ and $0\le a\le r$ one has $\int_a^r (r-s)^{-1/2}\,ds\le 2\sqrt r$. For real $K,M,D,R$ and $\tau>0$, if $R\le \frac{K}{\sqrt{\tau-a}}M+D$ holds for every $a$ with $0<a<\tau$, then $R\le \frac{K}{\sqrt{\tau}}M+D$.
--
--   Zeroth iterate. Let $\tau>0$, let $M$ be real, let $\tilde u_0$ be almost everywhere strongly measurable and let $|\tilde u_0(y)|\le M$ for all $y\in\mathbb R$. Then for every $x\in\mathbb R$
--   $$
--   \bigl|\,\widetilde{U_0(\tau)}\,'(x)\bigr|\le K_g\,\tau^{-1/2}M ,
--   $$
--   and $\widetilde{U_0(\tau)}$ is differentiable at every $x\in(0,1)$. Under mild existence data with horizon $T$ and radius $M$, nonnegative $A_L,A_F,B_F$, times $0<a<\ell\le h\le T$ and the contraction condition $B_{\rm w}<1$, one has $|\widetilde{U_0(t)}\,'(x)|\le G_*$ for all $t\in[\ell,h]$ and $x\in\mathbb R$, together with differentiability on $(0,1)$. For nonnegative $A_L,A_F,B_F$ and $\ell>0$ with $b_L<1$ one has $|\widetilde{U_0(\tau)}\,'(x)|\le P(\tau)$ for all $\tau\in(0,\ell]$ and $x\in\mathbb R$, together with differentiability on $(0,1)$. These are conditional on the stated contraction conditions.
--
--   Extension and integrability. For every $g:I\to\mathbb R$ and every $x\notin(0,1)$ one has $\tilde g'(x)=0$ in the above convention, so no differentiability at the endpoints is asserted. Suppose $A_L,A_F,B_F,G\ge0$, $n\in\mathbb N$ and $|q_n(s,y)|\le S(G)$ for all $s\in[a,h]$ and $y\in\mathbb R$. Then $q_n^{a,h}(s,\cdot)$ is integrable for every real $s$. For $0\le a<\tau\le T$ the extended iterate $\widetilde{U_{n+1}(a)}$ is almost everywhere strongly measurable and satisfies $|\widetilde{U_{n+1}(a)}|\le M$ on $\mathbb R$.
--
--   Restart identity. Assume $A_L,A_F,B_F,G\ge0$, $0<a<\tau\le h$, $\tau\le T$, $n\in\mathbb N$, the source bound $|q_n(s,y)|\le S(G)$ for $s\in[a,h]$ and $y\in\mathbb R$, and that for every $s\in[a,\tau]$ the flux $\Phi_n(s,\cdot)$ satisfies the regularity hypothesis for integration by parts against the conjugate heat kernel on $I$. Call these the restart hypotheses, and call the restart hypotheses together with joint measurability of $(s,y)\mapsto q_n^{a,h}(s,y)$ the extended restart hypotheses. Under the restart hypotheses, for every $x\in(0,1)$
--   $$
--   \widetilde{U_{n+1}(\tau)}(x)=\bigl(H_{\tau-a}\widetilde{U_{n+1}(a)}\bigr)(x)+\int_a^\tau \bigl(H_{\tau-s}\,q_n^{a,h}(s,\cdot)\bigr)(x)\,ds .
--   $$
--
--   Differentiation of the Duhamel term. Let $a<\tau$, $C_0\ge0$, and let $q:\mathbb R\times\mathbb R\to\mathbb R$ be jointly measurable with each $q(s,\cdot)$ integrable and $|q(s,y)|\le C_0$ for all $s,y$. Then for every $x\in\mathbb R$ the function $z\mapsto\int_a^\tau (H_{\tau-s}q(s,\cdot))(z)\,ds$ has derivative at $x$ equal to $\int_a^\tau \partial_x\bigl(H_{\tau-s}q(s,\cdot)\bigr)(x)\,ds$. Under the extended restart hypotheses the map $s\mapsto \partial_x(H_{\tau-s}q_n^{a,h}(s,\cdot))(x)$ is interval integrable on $[a,\tau]$ for every $x\in\mathbb R$. Under the extended restart hypotheses, for every $x\in(0,1)$ the function $\widetilde{U_{n+1}(\tau)}$ is differentiable at $x$ and
--   $$
--   \widetilde{U_{n+1}(\tau)}\,'(x)=\partial_x\bigl(H_{\tau-a}\widetilde{U_{n+1}(a)}\bigr)(x)+\int_a^\tau \partial_x\bigl(H_{\tau-s}\,q_n^{a,h}(s,\cdot)\bigr)(x)\,ds .
--   $$
--   A single statement under the extended restart hypotheses combines six facts. The restart datum $\widetilde{U_{n+1}(a)}$ is almost everywhere strongly measurable. It is bounded by $M$ on $\mathbb R$. The windowed source is integrable at each time. The gradient integrand is interval integrable for every $x\in\mathbb R$. The derivative identity holds on $(0,1)$. Differentiability holds on $(0,1)$.
--
--   Raw successor bound. Under the extended restart hypotheses, for every $x\in\mathbb R$
--   $$
--   \bigl|\widetilde{U_{n+1}(\tau)}\,'(x)\bigr|\le \frac{K_g}{\sqrt{\tau-a}}\,M+K_g\cdot 2\sqrt{\tau-a}\,S(G),
--   $$
--   and $\widetilde{U_{n+1}(\tau)}$ is differentiable on $(0,1)$.
--
--   Left-profile bound for the Duhamel term. Let $M,A_L,A_F,B_F,\ell\ge 0$ with $b_L<1$ and $0<a<\tau\le\ell$. Let $q$ be a family with each $q(s,\cdot)$ integrable and $|q(s,y)|\le L_0+\beta P(s)$ for all $s\in[a,\tau]$ and $y\in\mathbb R$. If $s\mapsto\partial_x(H_{\tau-s}q(s,\cdot))(x)$ is interval integrable on $[a,\tau]$, then
--   $$
--   \Bigl|\int_a^\tau \partial_x\bigl(H_{\tau-s}q(s,\cdot)\bigr)(x)\,ds\Bigr|\le K_g\Bigl(2\sqrt\tau\,(L_0+\beta D)+\beta\,C\,\kappa\Bigr).
--   $$
--
--   Successor steps. Both statements are conditional on bounds assumed for the source and on measurability and regularity of the windowed sources and fluxes. First let $A_L,A_F,B_F\ge0$, $0<\ell\le T$ and $b_L<1$. For every $n$, if the windowed source $q_n^{a',\tau'}$ is jointly measurable for all $0<a'<\tau'\le \ell$, if the flux $\Phi_n(s,\cdot)$ satisfies the integration by parts regularity hypothesis for all $s\in(0,\ell]$, and if $|q_n(s,y)|\le L_0+\beta P(s)$ for all $s\in(0,\ell]$ and $y\in\mathbb R$, then $|\widetilde{U_{n+1}(\tau)}\,'(x)|\le P(\tau)$ for all $\tau\in(0,\ell]$ and $x\in\mathbb R$, and $\widetilde{U_{n+1}(\tau)}$ is differentiable on $(0,1)$. Second let $A_L,A_F,B_F,G\ge0$ and $0<a<\ell\le h\le T$. For every $n$, if $q_n^{a,\tau'}$ is jointly measurable for all $\tau'\in(a,h]$, if $\Phi_n(s,\cdot)$ satisfies the same regularity hypothesis for all $s\in[a,h]$, and if $|q_n(s,y)|\le S(G)$ for all $s\in[a,h]$ and $y\in\mathbb R$, then for all $t\in[\ell,h]$ and $x\in\mathbb R$
--   $$
--   \bigl|\widetilde{U_{n+1}(t)}\,'(x)\bigr|\le A_{\rm w}+B_{\rm w}\,G ,
--   $$
--   and $\widetilde{U_{n+1}(t)}$ is differentiable on $(0,1)$.
--
--   These facts are single-step ingredients for gradient bounds on the truncated Picard iterates on the unit interval at positive times. The zeroth-iterate bounds are the base cases for the fixed-window bound and for the singular left profile. The restart identity, the differentiation of the Duhamel term and the two successor statements are the inductive step in the form of implications from a bound on the source of the iterate $n$ to a bound on the iterate $n+1$, with the homogeneous restart contribution and the Duhamel contribution estimated separately.
-- source:
--   Chemotaxis/Paper2/IntervalTruncatedPositiveTimeGradientAtoms.lean, lines 49-2010, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_37.hex_36.Def_Chemotaxis_PDE_IntervalSemigroupAtZero
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_52.hex_a6.Def_Chemotaxis_PDE_Interval_IntervalFullKernelLeibniz
import Definitions.hex_03.hex_94.Def_Chemotaxis_Paper2_IntervalBFormTruncatedPicard
import Definitions.hex_32.hex_7b.Def_Chemotaxis_Paper2_IntervalFullDuhamelRestart
import Definitions.hex_3e.hex_50.Def_Chemotaxis_Paper2_IntervalTruncatedChemFluxBound
import Definitions.hex_ee.hex_b6.Def_Chemotaxis_Paper2_IntervalTruncatedLeftProfileImplication
import Definitions.hex_60.hex_28.Def_Chemotaxis_Paper2_IntervalTruncatedWindowedSourceMeasurable
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
open MeasureTheory Set Filter
open scoped BigOperators Topology Real
noncomputable section
namespace Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.BFormPositiveDatumNegPart (truncatedChemFluxLifted truncatedConjugatePicardIter truncatedConjugateDuhamelMap
  truncatedLogisticLifted truncatedLogisticLocal TruncatedConjugateMildExistenceData)
open Chemotaxis.Paper2.TruncatedGradientWindow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem rpow_neg_half_eq_inv_sqrt {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt τ := by
  have hhalf : τ ^ ((1 : ℝ) / 2) = Real.sqrt τ := by
    rw [Real.rpow_div_two_eq_sqrt 1 hτ.le, Real.rpow_one]
  rw [show (-(1 / 2) : ℝ) = -((1 : ℝ) / 2) by norm_num,
    Real.rpow_neg hτ.le, hhalf, one_div]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem left_sub_kernel_interval_bound {a r : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (har : a ≤ r) :
    ∫ s in a..r, (r - s) ^ (-(1 / 2) : ℝ) ≤ 2 * Real.sqrt r := by
  have hnonneg :
      0 ≤ᶠ[ae (volume.restrict (Set.Ioc (0 : ℝ) r))]
        fun s : ℝ => (r - s) ^ (-(1 / 2) : ℝ) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards with s hs
    exact Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
  have hmono :
      ∫ s in a..r, (r - s) ^ (-(1 / 2) : ℝ)
        ≤ ∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2) : ℝ) :=
    intervalIntegral.integral_mono_interval
      (c := (0 : ℝ)) (d := r) ha har le_rfl hnonneg
      (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half r)
  calc
    ∫ s in a..r, (r - s) ^ (-(1 / 2) : ℝ)
        ≤ ∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2) : ℝ) := hmono
    _ = 2 * Real.sqrt r :=
        Chemotaxis.IntervalGradDuhamelBound.integral_sub_rpow_neg_half hr.le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem left_hom_restart_limit_bound
    {K M τ D R : ℝ} (hτ : 0 < τ)
    (hbound : ∀ a, 0 < a → a < τ →
      R ≤ K / Real.sqrt (τ - a) * M + D) :
    R ≤ K / Real.sqrt τ * M + D := by
  have hsub :
      Tendsto (fun a : ℝ => τ - a) (𝓝[>] (0 : ℝ)) (𝓝 τ) := by
    have h0 : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.sub h0)
  have hsqrt :
      Tendsto (fun a : ℝ => Real.sqrt (τ - a)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.sqrt τ)) :=
    Real.continuous_sqrt.tendsto τ |>.comp hsub
  have hsqrt_ne : Real.sqrt τ ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hτ)
  have hlim :
      Tendsto (fun a : ℝ => K / Real.sqrt (τ - a) * M + D)
        (𝓝[>] (0 : ℝ)) (𝓝 (K / Real.sqrt τ * M + D)) := by
    exact ((tendsto_const_nhds.div hsqrt hsqrt_ne).mul tendsto_const_nhds).add
      tendsto_const_nhds
  have hevent :
      (fun _ : ℝ => R) ≤ᶠ[𝓝[>] (0 : ℝ)]
        fun a : ℝ => K / Real.sqrt (τ - a) * M + D := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hτ)] with a ha_pos ha_lt
    exact hbound a ha_pos ha_lt
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hevent
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_zero_lift_deriv_abs_le
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {τ M : ℝ} (hτ : 0 < τ)
    (hmeas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    (hbound : ∀ y : ℝ, |intervalDomainLift u₀ y| ≤ M)
    (x : ℝ) :
    |deriv (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)) x|
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * τ ^ (-(1 / 2) : ℝ) * M := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg (intervalDomainLift u₀ 0)).trans (hbound 0)
  have hRhs_nonneg :
      0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * τ ^ (-(1 / 2) : ℝ) * M := by
    exact mul_nonneg
      (mul_nonneg
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
        (Real.rpow_nonneg hτ.le _)) hM_nonneg
  let Uconst : ℝ → intervalDomainPoint → ℝ :=
    fun _ => truncatedConjugatePicardIter p u₀ 0 τ
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hzero :
        deriv (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)) x = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_on_Iio
          Uconst 0 hx0)
    rw [hzero, abs_zero]
    exact hRhs_nonneg
  rcases lt_or_ge 1 x with hx1 | hx1
  · have hzero :
        deriv (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)) x = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_on_Ioi
          Uconst 0 hx1)
    rw [hzero, abs_zero]
    exact hRhs_nonneg
  rcases eq_or_lt_of_le hx0 with rfl | hx0lt
  · have hzero :
        deriv (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)) 0 = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_at_left
          Uconst 0)
    rw [hzero, abs_zero]
    exact hRhs_nonneg
  rcases eq_or_lt_of_le hx1 with hx1eq | hx1lt
  · subst x
    have hzero :
        deriv (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)) 1 = 0 := by
      simpa [Uconst] using
        (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_at_right
          Uconst 0)
    rw [hzero, abs_zero]
    exact hRhs_nonneg
  have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0lt, hx1lt⟩
  have hEq : Set.EqOn
      (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ))
      (fun y : ℝ => intervalFullSemigroupOperator τ (intervalDomainLift u₀) y)
      (Set.Icc (0 : ℝ) 1) := by
    intro y hy
    simp [truncatedConjugatePicardIter, intervalDomainLift, hy]
  have hderiv_eq :
      deriv (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)) x =
        deriv (fun y : ℝ =>
          intervalFullSemigroupOperator τ (intervalDomainLift u₀) y) x :=
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eqOn_Ioo_of_semigroup
      (t := τ) (f := intervalDomainLift u₀)
      (g := truncatedConjugatePicardIter p u₀ 0 τ) hEq hxIoo
  rw [hderiv_eq]
  exact
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
      hτ hmeas hbound x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_zero_lift_differentiableAt_Ioo
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {τ M : ℝ} (hτ : 0 < τ)
    (hmeas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    (hbound : ∀ y : ℝ, |intervalDomainLift u₀ y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ
      (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)) x := by
  have hEqOn : Set.EqOn
      (intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ))
      (fun y : ℝ => intervalFullSemigroupOperator τ (intervalDomainLift u₀) y)
      (Set.Icc (0 : ℝ) 1) := by
    intro y hy
    simp [truncatedConjugatePicardIter, intervalDomainLift, hy]
  have hEq :
      intervalDomainLift (truncatedConjugatePicardIter p u₀ 0 τ)
        =ᶠ[𝓝 x]
      (fun y : ℝ => intervalFullSemigroupOperator τ (intervalDomainLift u₀) y) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      (hEqOn.mono Set.Ioo_subset_Icc_self)
  exact
    (Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
      hτ hmeas hbound x).differentiableAt.congr_of_eventuallyEq hEq
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Zero-th truncated Picard iterate gradient bound on a positive window.

Analytic content: use positive-time restart/Chapman-Kolmogorov for the heat
semigroup, then apply the `L∞ -> W^{1,∞}` full-kernel bound to the restarted
datum, whose sup norm is controlled by `DT.hbase_ball`.  The final comparison is
the elementary parameter inequality putting the result below
`truncWindowFixedG`. -/
theorem truncatedConjugatePicardIter_zero_window_gradient
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    {A_L A_F B_F a lo hi : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F)
    (_ha_pos : 0 < a) (_ha_lt_lo : a < lo) (_hlo_le_hi : lo ≤ hi)
    (_hhiT : hi ≤ DT.T)
    (_hBcontr : truncWindowB B_F p.χ₀ a hi < 1) :
    IterGradOnWindow U lo hi 0
      (truncWindowFixedG DT.M A_L A_F B_F p.χ₀ a lo hi) := by
  intro τ hτlo _hτhi
  have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_trans _ha_pos _ha_lt_lo) hτlo
  have hloa_pos : 0 < lo - a := sub_pos.mpr _ha_lt_lo
  have hloa_le_τ : lo - a ≤ τ := by linarith
  have hK_nonneg :
      0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hM_nonneg : 0 ≤ DT.M := le_of_lt DT.hM
  refine ⟨fun x => by
    have hheat :
        |deriv (intervalDomainLift (U 0 τ)) x|
          ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * τ ^ (-(1 / 2) : ℝ) * DT.M := by
      rw [hU 0 τ]
      exact truncatedConjugatePicardIter_zero_lift_deriv_abs_le
        hτ_pos DT.hbase_lift_meas DT.hbase_lift_bound x
    have hsing :
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * τ ^ (-(1 / 2) : ℝ) * DT.M
          ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              / Real.sqrt (lo - a) * DT.M := by
      calc
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * τ ^ (-(1 / 2) : ℝ) * DT.M
            = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                / Real.sqrt τ * DT.M := by
              rw [rpow_neg_half_eq_inv_sqrt hτ_pos]
              ring
        _ = (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                * DT.M) / Real.sqrt τ := by ring
        _ ≤ (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                * DT.M) / Real.sqrt (lo - a) :=
              div_le_div_of_nonneg_left (mul_nonneg hK_nonneg hM_nonneg)
                (Real.sqrt_pos_of_pos hloa_pos)
                (Real.sqrt_le_sqrt hloa_le_τ)
        _ = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                / Real.sqrt (lo - a) * DT.M := by ring
    have hL_nonneg : 0 ≤ A_L + |p.χ₀| * A_F :=
      add_nonneg _hAL_nonneg (mul_nonneg (abs_nonneg p.χ₀) _hAF_nonneg)
    have hsrc_nonneg :
        0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * (2 * Real.sqrt (hi - a)) * (A_L + |p.χ₀| * A_F) := by
      exact mul_nonneg
        (mul_nonneg hK_nonneg
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
        hL_nonneg
    have hA_nonneg :
        0 ≤ truncWindowA DT.M A_L A_F p.χ₀ a lo hi := by
      unfold truncWindowA
      exact add_nonneg
        (mul_nonneg
          (div_nonneg hK_nonneg (Real.sqrt_nonneg _)) hM_nonneg)
        hsrc_nonneg
    have hA_ge_sing :
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (lo - a) * DT.M
          ≤ truncWindowA DT.M A_L A_F p.χ₀ a lo hi := by
      unfold truncWindowA
      exact le_add_of_nonneg_right hsrc_nonneg
    have hB_nonneg : 0 ≤ truncWindowB B_F p.χ₀ a hi := by
      unfold truncWindowB
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg hK_nonneg
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
          (abs_nonneg p.χ₀))
        _hBF_nonneg
    have hA_le_fixed :
        truncWindowA DT.M A_L A_F p.χ₀ a lo hi
          ≤ truncWindowFixedG DT.M A_L A_F B_F p.χ₀ a lo hi := by
      unfold truncWindowFixedG
      have hden_pos : 0 < 1 - truncWindowB B_F p.χ₀ a hi := by linarith
      rw [le_div_iff₀ hden_pos]
      nlinarith [mul_nonneg hA_nonneg hB_nonneg]
    exact hheat.trans (hsing.trans (hA_ge_sing.trans hA_le_fixed)),
    fun x hx => by
      rw [hU 0 τ]
      exact truncatedConjugatePicardIter_zero_lift_differentiableAt_Ioo
        hτ_pos DT.hbase_lift_meas DT.hbase_lift_bound hx⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Zero-th truncated Picard iterate left-profile gradient bound on `(0, lo]`.

This is the left-window analogue of
`truncatedConjugatePicardIter_zero_window_gradient`; it supplies the singular
`Cg*M/sqrt(t)` profile needed before the fixed positive restart window. -/
theorem truncatedConjugatePicardIter_zero_left_profile
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    {A_L A_F B_F lo : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hlo_pos : 0 < lo)
    (_hBcontr : truncLeftB B_F p.χ₀ lo < 1) :
    IterGradLeftProfile U DT.M A_L A_F B_F p.χ₀ lo 0 := by
  intro τ hτ _hτlo
  have hK_nonneg :
      0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hM_nonneg : 0 ≤ DT.M := le_of_lt DT.hM
  refine ⟨fun x => by
    have hheat :
        |deriv (intervalDomainLift (U 0 τ)) x|
          ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * τ ^ (-(1 / 2) : ℝ) * DT.M := by
      rw [hU 0 τ]
      exact truncatedConjugatePicardIter_zero_lift_deriv_abs_le
        hτ DT.hbase_lift_meas DT.hbase_lift_bound x
    have hsing :
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * τ ^ (-(1 / 2) : ℝ) * DT.M
          ≤ truncLeftSingularC DT.M / Real.sqrt τ := by
      have hsing_eq :
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * τ ^ (-(1 / 2) : ℝ) * DT.M
            = truncLeftSingularC DT.M / Real.sqrt τ := by
        calc
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * τ ^ (-(1 / 2) : ℝ) * DT.M
              = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                  / Real.sqrt τ * DT.M := by
                rw [rpow_neg_half_eq_inv_sqrt hτ]
                ring
          _ = truncLeftSingularC DT.M / Real.sqrt τ := by
                unfold truncLeftSingularC
                ring
      exact hsing_eq.le
    have hD_nonneg :
        0 ≤ truncLeftD DT.M A_L A_F B_F p.χ₀ lo := by
      exact Chemotaxis.Paper2.TruncatedGradientWindow.truncLeftD_nonneg
        hM_nonneg _hAL_nonneg _hAF_nonneg _hBF_nonneg _hlo_pos.le _hBcontr
    have hprofile :
        truncLeftSingularC DT.M / Real.sqrt τ
          ≤ truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo τ := by
      unfold truncLeftProfile
      exact le_add_of_nonneg_right hD_nonneg
    exact hheat.trans (hsing.trans hprofile),
    fun x hx => by
      rw [hU 0 τ]
      exact truncatedConjugatePicardIter_zero_lift_differentiableAt_Ioo
        hτ DT.hbase_lift_meas DT.hbase_lift_bound hx⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem intervalDomainLift_deriv_eq_zero_off_Ioo
    (g : intervalDomainPoint → ℝ) {x : ℝ}
    (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    deriv (intervalDomainLift g) x = 0 := by
  let Uconst : ℝ → intervalDomainPoint → ℝ := fun _ => g
  rcases lt_or_ge x 0 with hx0 | hx0
  · simpa [Uconst] using
      (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_on_Iio
        Uconst 0 hx0)
  rcases lt_or_ge 1 x with hx1 | hx1
  · simpa [Uconst] using
      (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_on_Ioi
        Uconst 0 hx1)
  rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
  · subst hx_eq
    simpa [Uconst] using
      (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_at_left
        Uconst 0)
  rcases eq_or_lt_of_le hx1 with hx_eq | hx_lt_one
  · subst hx_eq
    simpa [Uconst] using
      (Chemotaxis.Paper2.CompactSliceGradientBounds.deriv_lift_eq_zero_at_right
        Uconst 0)
  · exact False.elim (hx ⟨hx_pos, hx_lt_one⟩)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedWindowedSource_integrable_of_source_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G) :
    ∀ s, Integrable (truncatedWindowedSource Src n a hi s) (intervalMeasure 1) := by
  have hCsrc_nonneg :
      0 ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    unfold truncWindowSourceCL
    exact add_nonneg _hAL_nonneg
      (mul_nonneg (abs_nonneg p.χ₀)
        (add_nonneg _hAF_nonneg (mul_nonneg _hBF_nonneg _hG_nonneg)))
  have hmeas_iterates : ∀ k,
      Chemotaxis.IntervalMildPicard.HasJointMeasurability
        (truncatedConjugatePicardIter p u₀ k) := by
    intro k
    induction k with
    | zero => exact DT.hbase_meas
    | succ k ih => exact DT.hmeas_preserved _ ih
  have hU_meas_n : Measurable (fun q : ℝ × ℝ =>
      intervalDomainLift (U n q.1) q.2) := by
    have hfield :
        (fun q : ℝ × ℝ => intervalDomainLift (U n q.1) q.2)
          =
        (fun q : ℝ × ℝ =>
          intervalDomainLift (truncatedConjugatePicardIter p u₀ n q.1) q.2) := by
      funext q
      rw [hU n q.1]
    rw [hfield]
    exact hmeas_iterates n
  intro s
  by_cases hs : a ≤ s ∧ s ≤ hi
  · have hlift_meas : Measurable (fun y : ℝ => intervalDomainLift (U n s) y) :=
      hU_meas_n.comp measurable_prodMk_left
    have hpos_meas : Measurable
        (fun y : ℝ => positivePart (intervalDomainLift (U n s) y)) := by
      simpa [positivePart] using hlift_meas.max measurable_const
    have hpow_meas : Measurable
        (fun y : ℝ => (positivePart (intervalDomainLift (U n s) y)) ^ p.α) := by
      have hrpow : Measurable (fun r : ℝ => r ^ p.α) := by fun_prop
      exact hrpow.comp hpos_meas
    have hlog_meas : Measurable (fun y : ℝ =>
        truncatedLogisticLifted p (U n s) y) := by
      exact hlift_meas.mul (measurable_const.sub (measurable_const.mul hpow_meas))
    have hflux_deriv_meas : Measurable (fun y : ℝ =>
        deriv (truncatedChemFluxLifted p (U n s)) y) :=
      measurable_deriv _
    have hsrc_meas : Measurable (fun y : ℝ =>
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y) :=
      hlog_meas.sub (measurable_const.mul hflux_deriv_meas)
    have hSrc_fun :
        (fun y : ℝ => Src n s y)
          =
        (fun y : ℝ =>
          truncatedLogisticLifted p (U n s) y
            - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y) := by
      funext y
      exact hSrc n s y
    have hwin_eq :
        truncatedWindowedSource Src n a hi s = Src n s := by
      funext y
      simp [truncatedWindowedSource, hs]
    refine Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound
      (M := truncWindowSourceCL A_L A_F B_F p.χ₀ G) ?_ ?_
    · rw [hwin_eq]
      change AEStronglyMeasurable (fun y : ℝ => Src n s y) (intervalMeasure 1)
      rw [hSrc_fun]
      exact hsrc_meas.aestronglyMeasurable
    · intro y
      rw [hwin_eq]
      exact hsrc s hs.1 hs.2 y
  · refine Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound
      (M := truncWindowSourceCL A_L A_F B_F p.χ₀ G) ?_ ?_
    · have hwin_eq :
          truncatedWindowedSource Src n a hi s = fun _ : ℝ => 0 := by
        funext y
        simp [truncatedWindowedSource, hs]
      rw [hwin_eq]
      exact measurable_const.aestronglyMeasurable
    · intro y
      simp [truncatedWindowedSource, hs, hCsrc_nonneg]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_succ_restart_meas_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    {_a τ : ℝ}
    (_ha_nonneg : 0 ≤ _a) (ha_lt_τ : _a < τ) (hτT : τ ≤ DT.T)
    (n : ℕ) :
    AEStronglyMeasurable (intervalDomainLift (U (n + 1) _a)) (intervalMeasure 1)
      ∧ ∀ y : ℝ, |intervalDomainLift (U (n + 1) _a) y| ≤ DT.M := by
  have haT : _a ≤ DT.T := (le_of_lt ha_lt_τ).trans hτT
  have hball_cont_succ :=
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.truncatedConjugatePicardIter_ball
      p u₀ DT.hbase_ball DT.hbase_cont
      DT.hmapsTo DT.hcont_preserved DT.hbase_meas DT.hmeas_preserved (n + 1)
  have hrestart_meas :
      AEStronglyMeasurable (intervalDomainLift (U (n + 1) _a)) (intervalMeasure 1) := by
    by_cases ha0 : _a = 0
    · have hzero :
        intervalDomainLift (U (n + 1) _a) = fun _ : ℝ => 0 := by
        subst _a
        funext y
        rw [hU (n + 1) 0]
        simp [truncatedConjugatePicardIter, truncatedConjugateDuhamelMap,
          Chemotaxis.IntervalSemigroupAtZero.intervalFullSemigroupOperator_zero]
      rw [hzero]
      exact measurable_const.aestronglyMeasurable
    · have ha_pos : 0 < _a := lt_of_le_of_ne _ha_nonneg (Ne.symm ha0)
      have hcont : Continuous (U (n + 1) _a) := by
        rw [hU (n + 1) _a]
        exact hball_cont_succ.2 _a ha_pos haT
      exact
        IntervalDuhamelIntegrability.intervalDomainLift_aestronglyMeasurable_of_continuous
          hcont
  have hrestart_bound :
      ∀ y : ℝ, |intervalDomainLift (U (n + 1) _a) y| ≤ DT.M := by
    by_cases ha0 : _a = 0
    · have hzero :
        intervalDomainLift (U (n + 1) _a) = fun _ : ℝ => 0 := by
        subst _a
        funext y
        rw [hU (n + 1) 0]
        simp [truncatedConjugatePicardIter, truncatedConjugateDuhamelMap,
          Chemotaxis.IntervalSemigroupAtZero.intervalFullSemigroupOperator_zero]
      intro y
      rw [hzero]
      simpa using (le_of_lt DT.hM)
    · have ha_pos : 0 < _a := lt_of_le_of_ne _ha_nonneg (Ne.symm ha0)
      intro y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · rw [intervalDomainLift, dif_pos hy, hU (n + 1) _a]
        exact hball_cont_succ.1 _a ha_pos haT ⟨y, hy⟩
      · rw [intervalDomainLift, dif_neg hy, abs_zero]
        exact le_of_lt DT.hM
  exact ⟨hrestart_meas, hrestart_bound⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_succ_restart_value_identity_on_restart_window
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G τ : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (ha_lt_τ : a < τ)
    (hτhi : τ ≤ hi) (hτT : τ ≤ DT.T)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    (hflux_reg : ∀ s, a ≤ s → s ≤ τ →
      Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
        (truncatedChemFluxLifted p (U n s))) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (U (n + 1) τ) x =
        intervalFullSemigroupOperator (τ - a)
          (intervalDomainLift (U (n + 1) a)) x
          + ∫ s in a..τ,
              intervalFullSemigroupOperator (τ - s)
                (truncatedWindowedSource Src n a hi s) x := by
  have _ := hsrc
  intro x hx
  have hτ_pos : 0 < τ := ha_pos.trans ha_lt_τ
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  let q : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ τ then truncatedChemFluxLifted p (U n s) y else 0
  let ell : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ τ then truncatedLogisticLifted p (U n s) y else 0
  let Cq : ℝ := DT.M *
      (Real.sqrt (∑' k : ℕ,
        (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * DT.M ^ p.γ)))
  let Cell : ℝ := DT.M * (p.a + p.b * DT.M ^ p.α)
  have hball_cont :=
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.truncatedConjugatePicardIter_ball p u₀
      DT.hbase_ball DT.hbase_cont DT.hmapsTo DT.hcont_preserved
      DT.hbase_meas DT.hmeas_preserved n
  have hU_ball : ∀ s, 0 < s → s ≤ τ → ∀ z : intervalDomainPoint,
      |U n s z| ≤ DT.M := by
    intro s hs hsτ z
    rw [hU n s]
    exact hball_cont.1 s hs (hsτ.trans hτT) z
  have hU_cont : ∀ s, 0 < s → s ≤ τ → Continuous (U n s) := by
    intro s hs hsτ
    rw [hU n s]
    exact hball_cont.2 s hs (hsτ.trans hτT)
  have hmeas_iterates : ∀ k,
      Chemotaxis.IntervalMildPicard.HasJointMeasurability
        (truncatedConjugatePicardIter p u₀ k) := by
    intro k
    induction k with
    | zero => exact DT.hbase_meas
    | succ k ih => exact DT.hmeas_preserved _ ih
  have hU_joint : Measurable (fun z : ℝ × ℝ =>
      intervalDomainLift (U n z.1) z.2) := by
    have heq : (fun z : ℝ × ℝ => intervalDomainLift (U n z.1) z.2) =
        (fun z : ℝ × ℝ => intervalDomainLift
          (truncatedConjugatePicardIter p u₀ n z.1) z.2) := by
      funext z
      rw [hU n z.1]
    rw [heq]
    exact hmeas_iterates n
  have hq_raw_meas : Measurable (Function.uncurry
      (fun s => truncatedChemFluxLifted p (U n s))) :=
    truncatedChemFluxLifted_joint_measurable_of_lift_joint (p := p) hU_joint
  have hell_raw_meas : Measurable (Function.uncurry
      (fun s => truncatedLogisticLifted p (U n s))) :=
    truncatedLogisticLifted_joint_measurable_of_lift_joint (p := p) hU_joint
  have htime : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 ≤ τ} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hq_meas : Measurable (Function.uncurry q) := by
    change Measurable (fun z : ℝ × ℝ =>
      if 0 < z.1 ∧ z.1 ≤ τ then
        truncatedChemFluxLifted p (U n z.1) z.2 else 0)
    exact Measurable.ite htime hq_raw_meas measurable_const
  have hell_meas : Measurable (Function.uncurry ell) := by
    change Measurable (fun z : ℝ × ℝ =>
      if 0 < z.1 ∧ z.1 ≤ τ then
        truncatedLogisticLifted p (U n z.1) z.2 else 0)
    exact Measurable.ite htime hell_raw_meas measurable_const
  have hGamma : 0 ≤ Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
      (2 * (p.ν * DT.M ^ p.γ)) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg DT.hM.le _)))
  have hCq : 0 ≤ Cq := by
    dsimp [Cq]
    exact mul_nonneg DT.hM.le hGamma
  have hCell : 0 ≤ Cell := by
    dsimp [Cell]
    exact mul_nonneg DT.hM.le
      (add_nonneg p.ha
        (mul_nonneg p.hb (Real.rpow_nonneg DT.hM.le _)))
  have hq_bound : ∀ s y, |q s y| ≤ Cq := by
    intro s y
    by_cases hs : 0 < s ∧ s ≤ τ
    · simpa [q, Cq, hs] using
        (truncatedChemFluxLifted_abs_le_of_abs_ball p DT.hM
          (hU_cont s hs.1 hs.2) (hU_ball s hs.1 hs.2) y)
    · simp [q, hs, hCq]
  have hell_bound : ∀ s y, |ell s y| ≤ Cell := by
    intro s y
    by_cases hs : 0 < s ∧ s ≤ τ
    · simpa [ell, Cell, hs] using
        (truncatedLogisticLifted_abs_le_of_abs_ball p DT.hM
          (hU_ball s hs.1 hs.2) y)
    · simp [ell, hs, hCell]
  have hq_int : ∀ s, Integrable (q s) (intervalMeasure 1) := fun s =>
    Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound
      (hq_meas.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hq_bound s)
  have hell_int : ∀ s, Integrable (ell s) (intervalMeasure 1) := fun s =>
    Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound
      (hell_meas.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hell_bound s)
  have hf_int : Integrable (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound
      DT.hbase_lift_meas DT.hbase_lift_bound
  have hB0τ :
      (∫ s in (0 : ℝ)..τ,
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
          (τ - s) (q s) x) =
      ∫ s in (0 : ℝ)..τ,
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
          (τ - s) (truncatedChemFluxLifted p (U n s)) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hsIoc : s ∈ Set.Ioc (0 : ℝ) τ := by
      simpa [Set.uIoc_of_le hτ_pos.le] using hs
    simp [q, hsIoc.1, hsIoc.2]
  have hL0τ :
      (∫ s in (0 : ℝ)..τ,
        intervalFullSemigroupOperator (τ - s) (ell s) x) =
      ∫ s in (0 : ℝ)..τ,
        intervalFullSemigroupOperator (τ - s)
          (truncatedLogisticLifted p (U n s)) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hsIoc : s ∈ Set.Ioc (0 : ℝ) τ := by
      simpa [Set.uIoc_of_le hτ_pos.le] using hs
    simp [ell, hsIoc.1, hsIoc.2]
  have hB0a : ∀ y,
      (∫ s in (0 : ℝ)..a,
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
          (a - s) (q s) y) =
      ∫ s in (0 : ℝ)..a,
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
          (a - s) (truncatedChemFluxLifted p (U n s)) y := by
    intro y
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hsIoc : s ∈ Set.Ioc (0 : ℝ) a := by
      simpa [Set.uIoc_of_le ha_pos.le] using hs
    simp [q, hsIoc.1, hsIoc.2.trans ha_lt_τ.le]
  have hL0a : ∀ y,
      (∫ s in (0 : ℝ)..a,
        intervalFullSemigroupOperator (a - s) (ell s) y) =
      ∫ s in (0 : ℝ)..a,
        intervalFullSemigroupOperator (a - s)
          (truncatedLogisticLifted p (U n s)) y := by
    intro y
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hsIoc : s ∈ Set.Ioc (0 : ℝ) a := by
      simpa [Set.uIoc_of_le ha_pos.le] using hs
    simp [ell, hsIoc.1, hsIoc.2.trans ha_lt_τ.le]
  have hU_formula : ∀ t z, z ∈ Set.Icc (0 : ℝ) 1 →
      intervalDomainLift (U (n + 1) t) z =
        intervalFullSemigroupOperator t (intervalDomainLift u₀) z +
        (-p.χ₀) * (∫ s in (0 : ℝ)..t,
          Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
            (t - s) (truncatedChemFluxLifted p (U n s)) z) +
        ∫ s in (0 : ℝ)..t,
          intervalFullSemigroupOperator (t - s)
            (truncatedLogisticLifted p (U n s)) z := by
    intro t z hz
    rw [intervalDomainLift, dif_pos hz, hU (n + 1) t]
    change truncatedConjugateDuhamelMap p u₀
      (truncatedConjugatePicardIter p u₀ n) t ⟨z, hz⟩ = _
    have hn : truncatedConjugatePicardIter p u₀ n = fun s => U n s := by
      funext s
      exact (hU n s).symm
    rw [hn]
    rfl
  let inner : ℝ → ℝ := fun y =>
    intervalFullSemigroupOperator a (intervalDomainLift u₀) y +
    (-p.χ₀) * (∫ s in (0 : ℝ)..a,
      Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
        (a - s) (q s) y) +
    ∫ s in (0 : ℝ)..a,
      intervalFullSemigroupOperator (a - s) (ell s) y
  have hinner : Set.EqOn inner (intervalDomainLift (U (n + 1) a))
      (Set.Icc (0 : ℝ) 1) := by
    intro y hy
    dsimp [inner]
    rw [hB0a y, hL0a y]
    exact (hU_formula a y hy).symm
  have hSinner : intervalFullSemigroupOperator (τ - a) inner x =
      intervalFullSemigroupOperator (τ - a)
        (intervalDomainLift (U (n + 1) a)) x := by
    unfold intervalFullSemigroupOperator
    apply integral_congr_ae
    simp only [Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [hinner hy]
  have hrestart :=
    Chemotaxis.Paper2.IntervalFullDuhamelRestart.intervalBFormDuhamel_restart
      ha_pos ha_lt_τ DT.hbase_lift_meas hf_int DT.hM.le
      DT.hbase_lift_bound hq_meas hq_int hCq hq_bound
      hell_meas hell_int hCell hell_bound (-p.χ₀) hxIcc
  change intervalFullSemigroupOperator τ (intervalDomainLift u₀) x +
      (-p.χ₀) * (∫ s in (0 : ℝ)..τ,
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
          (τ - s) (q s) x) +
      ∫ s in (0 : ℝ)..τ,
        intervalFullSemigroupOperator (τ - s) (ell s) x =
    intervalFullSemigroupOperator (τ - a) inner x +
      (-p.χ₀) * (∫ s in a..τ,
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
          (τ - s) (q s) x) +
      ∫ s in a..τ,
        intervalFullSemigroupOperator (τ - s) (ell s) x at hrestart
  have hleft : intervalDomainLift (U (n + 1) τ) x =
      intervalFullSemigroupOperator τ (intervalDomainLift u₀) x +
      (-p.χ₀) * (∫ s in (0 : ℝ)..τ,
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
          (τ - s) (q s) x) +
      ∫ s in (0 : ℝ)..τ,
        intervalFullSemigroupOperator (τ - s) (ell s) x := by
    rw [hB0τ, hL0τ]
    exact hU_formula τ x hxIcc
  have hqreg : ∀ s, a ≤ s → s ≤ τ →
      Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity (q s) := by
    intro s has hsτ
    have hspos : 0 < s := ha_pos.trans_le has
    simpa [q, hspos, hsτ] using hflux_reg s has hsτ
  have hq0 : ∀ s, q s 0 = 0 := by
    intro s
    by_cases hs : 0 < s ∧ s ≤ τ
    · simp only [q, hs]
      unfold truncatedChemFluxLifted
      rw [Chemotaxis.Paper2.resolverGradReal_zero]
      simp
    · simp [q, hs]
  have hq1 : ∀ s, q s 1 = 0 := by
    intro s
    by_cases hs : 0 < s ∧ s ≤ τ
    · simp only [q, hs]
      unfold truncatedChemFluxLifted
      rw [Chemotaxis.Paper2.resolverGradReal_one]
      simp
    · simp [q, hs]
  have hrepr : ∀ s, a ≤ s → s ≤ τ → ∀ y,
      truncatedWindowedSource Src n a hi s y =
        ell s y - p.χ₀ * deriv (q s) y := by
    intro s has hsτ y
    have hspos : 0 < s := ha_pos.trans_le has
    have hshi : s ≤ hi := hsτ.trans hτhi
    have hqeq : q s = truncatedChemFluxLifted p (U n s) := by
      funext z
      simp [q, hspos, hsτ]
    have helleq : ell s = truncatedLogisticLifted p (U n s) := by
      funext z
      simp [ell, hspos, hsτ]
    rw [hqeq, helleq]
    simp [truncatedWindowedSource, has, hshi, hSrc n s y]
  have htail :=
    Chemotaxis.Paper2.IntervalFullDuhamelRestart.intervalBFormTail_eq_fullSource_of_regularity
      ha_pos.le hτ_pos ha_lt_τ hq_meas hq_int hCq hq_bound
      hell_meas hell_int hCell hell_bound hqreg hq0 hq1 hrepr x
  calc
    intervalDomainLift (U (n + 1) τ) x =
        intervalFullSemigroupOperator τ (intervalDomainLift u₀) x +
          (-p.χ₀) * (∫ s in (0 : ℝ)..τ,
            Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
              (τ - s) (q s) x) +
          ∫ s in (0 : ℝ)..τ,
            intervalFullSemigroupOperator (τ - s) (ell s) x := hleft
    _ = intervalFullSemigroupOperator (τ - a) inner x +
          (-p.χ₀) * (∫ s in a..τ,
            Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
              (τ - s) (q s) x) +
          ∫ s in a..τ,
            intervalFullSemigroupOperator (τ - s) (ell s) x := hrestart
    _ = intervalFullSemigroupOperator (τ - a)
          (intervalDomainLift (U (n + 1) a)) x +
          ((-p.χ₀) * (∫ s in a..τ,
            Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator
              (τ - s) (q s) x) +
          ∫ s in a..τ,
            intervalFullSemigroupOperator (τ - s) (ell s) x) := by
            rw [hSinner]
            ring
    _ = intervalFullSemigroupOperator (τ - a)
          (intervalDomainLift (U (n + 1) a)) x +
          ∫ s in a..τ, intervalFullSemigroupOperator (τ - s)
            (truncatedWindowedSource Src n a hi s) x := by rw [htail]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_s_dependent_aestronglyMeasurable_x) in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero) in
 theorem shiftedFullDuhamel_hasDerivAt_of_bounded_source
    {a τ C : ℝ} (ha_lt_τ : a < τ)
    {q : ℝ → ℝ → ℝ}
    (hq_meas : Measurable (Function.uncurry q))
    (hq_int : ∀ s, Integrable (q s) (intervalMeasure 1))
    (hC_nonneg : 0 ≤ C)
    (hq_sup : ∀ s y, |q s y| ≤ C) :
    ∀ x : ℝ,
      HasDerivAt
        (fun z : ℝ =>
          ∫ s in a..τ, intervalFullSemigroupOperator (τ - s) (q s) z)
        (∫ s in a..τ,
          deriv (fun z : ℝ =>
            intervalFullSemigroupOperator (τ - s) (q s) z) x)
        x := by
  intro x
  let qshift : ℝ → ℝ → ℝ := fun r y => q (r + a) y
  have hτa_pos : 0 < τ - a := sub_pos.mpr ha_lt_τ
  have hqshift_meas : Measurable (Function.uncurry qshift) := by
    change Measurable (fun q' : ℝ × ℝ => q (q'.1 + a) q'.2)
    exact hq_meas.comp ((measurable_fst.add_const a).prodMk measurable_snd)
  have hqshift_int : ∀ r, Integrable (qshift r) (intervalMeasure 1) := by
    intro r
    exact hq_int (r + a)
  have hqshift_sup : ∀ r y, |qshift r y| ≤ C := by
    intro r y
    exact hq_sup (r + a) y
  have hqshift_ae : AEStronglyMeasurable (Function.uncurry qshift)
      ((volume.restrict (Set.uIoc (0 : ℝ) (τ - a))).prod (intervalMeasure 1)) :=
    hqshift_meas.aestronglyMeasurable
  have hval_meas : ∀ z : ℝ, AEStronglyMeasurable
      (fun s : ℝ => intervalFullSemigroupOperator ((τ - a) - s) (qshift s) z)
      (volume.restrict (Set.uIoc (0 : ℝ) (τ - a))) := fun z =>
    intervalFullSemigroupOperator_s_dependent_aestronglyMeasurable_x
      hτa_pos hqshift_ae z
  have hderiv_meas : AEStronglyMeasurable
      (fun s : ℝ =>
        deriv (fun z : ℝ =>
          intervalFullSemigroupOperator ((τ - a) - s) (qshift s) z) x)
      (volume.restrict (Set.uIoc (0 : ℝ) (τ - a))) :=
    intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero
      hτa_pos hqshift_ae hqshift_int hqshift_sup x
  have hDom_int : IntervalIntegrable
      (fun s : ℝ =>
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * C * ((τ - a) - s) ^ (-(1 / 2 : ℝ)))
      volume (0 : ℝ) (τ - a) := by
    rw [show (fun s : ℝ =>
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * C * ((τ - a) - s) ^ (-(1 / 2 : ℝ)))
        =
      (fun s : ℝ =>
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * C) * ((τ - a) - s) ^ (-(1 / 2 : ℝ))) from by
        funext s
        ring]
    exact
      (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half
        (τ - a)).const_mul _
  have hzero :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullCoupledDuhamel_grad_integral_hasDerivAt
      (t := τ - a) hτa_pos hqshift_int hC_nonneg hqshift_sup x
      hval_meas hderiv_meas hDom_int
  have hfun_shift :
      (fun z : ℝ =>
          ∫ s in a..τ, intervalFullSemigroupOperator (τ - s) (q s) z)
        =
      (fun z : ℝ =>
          ∫ r in (0 : ℝ)..(τ - a),
            intervalFullSemigroupOperator ((τ - a) - r) (qshift r) z) := by
    funext z
    let F : ℝ → ℝ := fun s : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z
    have hF_shift :
        (fun r : ℝ => intervalFullSemigroupOperator ((τ - a) - r) (qshift r) z)
          = fun r : ℝ => F (r + a) := by
      funext r
      dsimp [F, qshift]
      rw [show (τ - a) - r = τ - (r + a) by ring]
    rw [hF_shift]
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := F) (a := (0 : ℝ)) (b := τ - a) a
    simpa [F] using hcomp.symm
  have hderiv_shift :
      (∫ s in a..τ,
          deriv (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x)
        =
      ∫ r in (0 : ℝ)..(τ - a),
        deriv (fun z : ℝ =>
          intervalFullSemigroupOperator ((τ - a) - r) (qshift r) z) x := by
    let F : ℝ → ℝ := fun s : ℝ =>
      deriv (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x
    have hF_shift :
        (fun r : ℝ => deriv
          (fun z : ℝ => intervalFullSemigroupOperator ((τ - a) - r) (qshift r) z) x)
          = fun r : ℝ => F (r + a) := by
      funext r
      dsimp [F, qshift]
      rw [show (τ - a) - r = τ - (r + a) by ring]
    rw [hF_shift]
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := F) (a := (0 : ℝ)) (b := τ - a) a
    simpa [F] using hcomp.symm
  rw [hfun_shift, hderiv_shift]
  exact hzero
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem
    truncatedConjugatePicardIter_succ_gradientIntegrand_intervalIntegrable_on_restart_window
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G τ : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (ha_lt_τ : a < τ)
    (hτhi : τ ≤ hi) (hτT : τ ≤ DT.T)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    (hsource_meas :
      Measurable (Function.uncurry (truncatedWindowedSource Src n a hi))) :
    ∀ x : ℝ, IntervalIntegrable
      (fun s : ℝ => deriv
        (fun z : ℝ =>
          intervalFullSemigroupOperator (τ - s)
            (truncatedWindowedSource Src n a hi s) z) x)
      volume a τ := by
  have _ := hU
  have _ := hSrc
  have _ := ha_pos
  have _ := hτhi
  have _ := hτT
  intro x
  let q : ℝ → ℝ → ℝ := truncatedWindowedSource Src n a hi
  let qshift : ℝ → ℝ → ℝ := fun r y => q (r + a) y
  have hτa_pos : 0 < τ - a := sub_pos.mpr ha_lt_τ
  have hCsrc_nonneg :
      0 ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    unfold truncWindowSourceCL
    exact add_nonneg _hAL_nonneg
      (mul_nonneg (abs_nonneg p.χ₀)
        (add_nonneg _hAF_nonneg (mul_nonneg _hBF_nonneg _hG_nonneg)))
  have hq_meas : Measurable (Function.uncurry q) := by
    exact hsource_meas
  have hqshift_meas : Measurable (Function.uncurry qshift) := by
    change Measurable (fun q' : ℝ × ℝ => q (q'.1 + a) q'.2)
    exact hq_meas.comp ((measurable_fst.add_const a).prodMk measurable_snd)
  have hq_sup : ∀ s y, |q s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    intro s y
    by_cases hs : a ≤ s ∧ s ≤ hi
    · simpa [q, truncatedWindowedSource, hs] using hsrc s hs.1 hs.2 y
    · simp [q, truncatedWindowedSource, hs, hCsrc_nonneg]
  have hqshift_sup : ∀ r y, |qshift r y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    intro r y
    exact hq_sup (r + a) y
  have hg_shift : IntervalIntegrable
      (fun r : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator ((τ - a) - r) (qshift r) z) x)
      volume (0 : ℝ) (τ - a) :=
    Chemotaxis.IntervalDuhamelIntegrability.gradDuhamel_intervalIntegrable_of_joint_measurable
      (t := τ - a) hτa_pos hqshift_meas hCsrc_nonneg hqshift_sup x
  let F : ℝ → ℝ := fun s : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x
  have hF_shift :
      (fun r : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator ((τ - a) - r) (qshift r) z) x)
        = fun r : ℝ => F (r + a) := by
    funext r
    dsimp [F, qshift, q]
    rw [show (τ - a) - r = τ - (r + a) by ring]
  have hF_comp : IntervalIntegrable (fun r : ℝ => F (r + a))
      volume (0 : ℝ) (τ - a) := by
    simpa [hF_shift] using hg_shift
  have hF_int : IntervalIntegrable F volume ((0 : ℝ) + a) ((τ - a) + a) :=
    (IntervalIntegrable.comp_add_right_iff
      (f := F) (a := (0 : ℝ)) (b := τ - a) (c := a)).mp hF_comp
  simpa [F, q] using hF_int
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_succ_restart_hasDerivAt_Ioo_core
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G τ : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (ha_lt_τ : a < τ)
    (hτhi : τ ≤ hi) (hτT : τ ≤ DT.T)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    (hsource_meas :
      Measurable (Function.uncurry (truncatedWindowedSource Src n a hi)))
    (hflux_reg : ∀ s, a ≤ s → s ≤ τ →
      Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
        (truncatedChemFluxLifted p (U n s))) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (intervalDomainLift (U (n + 1) τ))
        (deriv
            (fun z : ℝ =>
              intervalFullSemigroupOperator (τ - a)
                (intervalDomainLift (U (n + 1) a)) z) x
          + ∫ s in a..τ, deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - s)
                  (truncatedWindowedSource Src n a hi s) z) x)
        x := by
  intro x hx
  have hτa_pos : 0 < τ - a := sub_pos.mpr ha_lt_τ
  rcases truncatedConjugatePicardIter_succ_restart_meas_bound
      (p := p) (u₀ := u₀) DT U hU ha_pos.le ha_lt_τ hτT n with
    ⟨hrestart_meas, hrestart_bound⟩
  have hq_int :
      ∀ s, Integrable (truncatedWindowedSource Src n a hi s) (intervalMeasure 1) :=
    truncatedWindowedSource_integrable_of_source_bound
      DT U hU Src hSrc _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg n hsrc
  have hq_meas :
      Measurable (Function.uncurry (truncatedWindowedSource Src n a hi)) :=
    hsource_meas
  have hCsrc_nonneg :
      0 ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    unfold truncWindowSourceCL
    exact add_nonneg _hAL_nonneg
      (mul_nonneg (abs_nonneg p.χ₀)
        (add_nonneg _hAF_nonneg (mul_nonneg _hBF_nonneg _hG_nonneg)))
  have hwin_sup :
      ∀ s y, |truncatedWindowedSource Src n a hi s y|
        ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    intro s y
    by_cases hs : a ≤ s ∧ s ≤ hi
    · simpa [truncatedWindowedSource, hs] using hsrc s hs.1 hs.2 y
    · simp [truncatedWindowedSource, hs, hCsrc_nonneg]
  have hhom :
      HasDerivAt
        (fun z : ℝ =>
          intervalFullSemigroupOperator (τ - a)
            (intervalDomainLift (U (n + 1) a)) z)
        (deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator (τ - a)
              (intervalDomainLift (U (n + 1) a)) z) x)
        x :=
    by
      have h :=
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
          hτa_pos hrestart_meas hrestart_bound x
      rw [h.deriv]
      exact h
  have hduh :
      HasDerivAt
        (fun z : ℝ =>
          ∫ s in a..τ,
            intervalFullSemigroupOperator (τ - s)
              (truncatedWindowedSource Src n a hi s) z)
        (∫ s in a..τ, deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator (τ - s)
              (truncatedWindowedSource Src n a hi s) z) x)
        x :=
    shiftedFullDuhamel_hasDerivAt_of_bounded_source ha_lt_τ hq_meas hq_int
      hCsrc_nonneg hwin_sup x
  have hmodel :
      HasDerivAt
        (fun z : ℝ =>
          intervalFullSemigroupOperator (τ - a)
            (intervalDomainLift (U (n + 1) a)) z
            + ∫ s in a..τ,
                intervalFullSemigroupOperator (τ - s)
                  (truncatedWindowedSource Src n a hi s) z)
        (deriv
            (fun z : ℝ =>
              intervalFullSemigroupOperator (τ - a)
                (intervalDomainLift (U (n + 1) a)) z) x
          + ∫ s in a..τ, deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - s)
                  (truncatedWindowedSource Src n a hi s) z) x)
        x := hhom.add hduh
  have hvalue_on : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (U (n + 1) τ) z =
        intervalFullSemigroupOperator (τ - a)
          (intervalDomainLift (U (n + 1) a)) z
          + ∫ s in a..τ,
              intervalFullSemigroupOperator (τ - s)
                (truncatedWindowedSource Src n a hi s) z :=
    truncatedConjugatePicardIter_succ_restart_value_identity_on_restart_window
      DT U hU Src hSrc
      _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
      ha_pos ha_lt_τ hτhi hτT n hsrc hflux_reg
  have heq :
      intervalDomainLift (U (n + 1) τ)
        =ᶠ[𝓝 x]
      (fun z : ℝ =>
        intervalFullSemigroupOperator (τ - a)
          (intervalDomainLift (U (n + 1) a)) z
          + ∫ s in a..τ,
              intervalFullSemigroupOperator (τ - s)
                (truncatedWindowedSource Src n a hi s) z) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hvalue_on
  exact hmodel.congr_of_eventuallyEq heq
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_succ_restart_deriv_identity_on_restart_window
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G τ : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (ha_lt_τ : a < τ)
    (hτhi : τ ≤ hi) (hτT : τ ≤ DT.T)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    (hsource_meas :
      Measurable (Function.uncurry (truncatedWindowedSource Src n a hi)))
    (hflux_reg : ∀ s, a ≤ s → s ≤ τ →
      Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
        (truncatedChemFluxLifted p (U n s))) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (intervalDomainLift (U (n + 1) τ)) x =
        deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator (τ - a)
              (intervalDomainLift (U (n + 1) a)) z) x
          + ∫ s in a..τ, deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - s)
                  (truncatedWindowedSource Src n a hi s) z) x := by
  intro x hx
  exact
    (truncatedConjugatePicardIter_succ_restart_hasDerivAt_Ioo_core
      DT U hU Src hSrc
      _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
      ha_pos ha_lt_τ hτhi hτT n hsrc hsource_meas hflux_reg x hx).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_succ_interior_differentiableAt_on_restart_window
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G τ : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (ha_lt_τ : a < τ)
    (hτhi : τ ≤ hi) (hτT : τ ≤ DT.T)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    (hsource_meas :
      Measurable (Function.uncurry (truncatedWindowedSource Src n a hi)))
    (hflux_reg : ∀ s, a ≤ s → s ≤ τ →
      Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
        (truncatedChemFluxLifted p (U n s))) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (intervalDomainLift (U (n + 1) τ)) x := by
  intro x hx
  exact
    (truncatedConjugatePicardIter_succ_restart_hasDerivAt_Ioo_core
      DT U hU Src hSrc
      _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
      ha_pos ha_lt_τ hτhi hτT n hsrc hsource_meas hflux_reg x hx).differentiableAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_succ_restart_gradient_split
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G τ : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (ha_lt_τ : a < τ)
    (hτhi : τ ≤ hi) (hτT : τ ≤ DT.T)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    (hsource_meas :
      Measurable (Function.uncurry (truncatedWindowedSource Src n a hi)))
    (hflux_reg : ∀ s, a ≤ s → s ≤ τ →
      Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
        (truncatedChemFluxLifted p (U n s))) :
    AEStronglyMeasurable (intervalDomainLift (U (n + 1) a)) (intervalMeasure 1)
      ∧ (∀ y : ℝ, |intervalDomainLift (U (n + 1) a) y| ≤ DT.M)
      ∧ (∀ s, Integrable (truncatedWindowedSource Src n a hi s) (intervalMeasure 1))
      ∧ (∀ x : ℝ, IntervalIntegrable
          (fun s : ℝ => deriv
            (fun z : ℝ =>
              intervalFullSemigroupOperator (τ - s)
                (truncatedWindowedSource Src n a hi s) z) x)
          volume a τ)
      ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1,
          deriv (intervalDomainLift (U (n + 1) τ)) x =
            deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - a)
                  (intervalDomainLift (U (n + 1) a)) z) x
              + ∫ s in a..τ, deriv
                  (fun z : ℝ =>
                    intervalFullSemigroupOperator (τ - s)
                      (truncatedWindowedSource Src n a hi s) z) x)
        ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            DifferentiableAt ℝ (intervalDomainLift (U (n + 1) τ)) x := by
    rcases truncatedConjugatePicardIter_succ_restart_meas_bound
        (p := p) (u₀ := u₀) DT U hU ha_pos.le ha_lt_τ hτT n with
      ⟨hrestart_meas, hrestart_bound⟩
    have hq_int :
        ∀ s, Integrable (truncatedWindowedSource Src n a hi s) (intervalMeasure 1) :=
      truncatedWindowedSource_integrable_of_source_bound
        DT U hU Src hSrc _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg n hsrc
    have hg_int :
        ∀ x : ℝ, IntervalIntegrable
            (fun s : ℝ => deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - s)
                  (truncatedWindowedSource Src n a hi s) z) x)
            volume a τ :=
      truncatedConjugatePicardIter_succ_gradientIntegrand_intervalIntegrable_on_restart_window
        DT U hU Src hSrc
        _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
        ha_pos ha_lt_τ hτhi hτT n hsrc hsource_meas
    have hsplit :
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            deriv (intervalDomainLift (U (n + 1) τ)) x =
              deriv
                (fun z : ℝ =>
                  intervalFullSemigroupOperator (τ - a)
                    (intervalDomainLift (U (n + 1) a)) z) x
                + ∫ s in a..τ, deriv
                    (fun z : ℝ =>
                      intervalFullSemigroupOperator (τ - s)
                        (truncatedWindowedSource Src n a hi s) z) x :=
      truncatedConjugatePicardIter_succ_restart_deriv_identity_on_restart_window
        DT U hU Src hSrc
        _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
        ha_pos ha_lt_τ hτhi hτT n hsrc hsource_meas hflux_reg
    have hdiff :
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            DifferentiableAt ℝ (intervalDomainLift (U (n + 1) τ)) x :=
      truncatedConjugatePicardIter_succ_interior_differentiableAt_on_restart_window
        DT U hU Src hSrc
        _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
        ha_pos ha_lt_τ hτhi hτT n hsrc hsource_meas hflux_reg
    exact ⟨hrestart_meas, hrestart_bound, hq_int, hg_int, hsplit, hdiff⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem truncatedConjugatePicardIter_succ_restart_gradient_raw
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a hi G τ : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (ha_lt_τ : a < τ)
    (hτhi : τ ≤ hi) (hτT : τ ≤ DT.T)
    (n : ℕ)
    (hsrc : ∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
      |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    (hsource_meas :
      Measurable (Function.uncurry (truncatedWindowedSource Src n a hi)))
    (hflux_reg : ∀ s, a ≤ s → s ≤ τ →
      Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
        (truncatedChemFluxLifted p (U n s))) :
    (∀ x : ℝ,
      |deriv (intervalDomainLift (U (n + 1) τ)) x|
        ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (τ - a) * DT.M
          + Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * (2 * Real.sqrt (τ - a))
            * truncWindowSourceCL A_L A_F B_F p.χ₀ G)
    ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (intervalDomainLift (U (n + 1) τ)) x := by
  have hτa_pos : 0 < τ - a := sub_pos.mpr ha_lt_τ
  have hK_nonneg :
      0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hM_nonneg : 0 ≤ DT.M := le_of_lt DT.hM
  have hCsrc_nonneg :
      0 ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    unfold truncWindowSourceCL
    exact add_nonneg _hAL_nonneg
      (mul_nonneg (abs_nonneg p.χ₀)
        (add_nonneg _hAF_nonneg (mul_nonneg _hBF_nonneg _hG_nonneg)))
  have hwin_sup :
      ∀ s y, |truncatedWindowedSource Src n a hi s y|
        ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    intro s y
    by_cases hs : a ≤ s ∧ s ≤ hi
    · simpa [truncatedWindowedSource, hs] using hsrc s hs.1 hs.2 y
    · simp [truncatedWindowedSource, hs, hCsrc_nonneg]
  rcases truncatedConjugatePicardIter_succ_restart_gradient_split
      DT U hU Src hSrc
      _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
      ha_pos ha_lt_τ hτhi hτT n hsrc hsource_meas hflux_reg with
    ⟨hrestart_meas, hrestart_bound, hq_int, hg_int, hsplit, hdiff⟩
  refine ⟨?_, hdiff⟩
  intro x
  have hhom :
      |deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator (τ - a)
              (intervalDomainLift (U (n + 1) a)) z) x|
        ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (τ - a) * DT.M := by
    have h :=
      IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
        hτa_pos hrestart_meas hrestart_bound x
    calc
      |deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator (τ - a)
              (intervalDomainLift (U (n + 1) a)) z) x|
          ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * (τ - a) ^ (-(1 / 2) : ℝ) * DT.M := h
      _ = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              / Real.sqrt (τ - a) * DT.M := by
            rw [rpow_neg_half_eq_inv_sqrt hτa_pos]
            ring
  have hduh :
      |∫ s in a..τ, deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator (τ - s)
              (truncatedWindowedSource Src n a hi s) z) x|
        ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * (2 * Real.sqrt (τ - a))
            * truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    exact
      Chemotaxis.Paper2.TruncatedGradientWindow.gradDuhamel_shifted_sup_bound
        (a := a) (t := τ) (T := τ) ha_pos.le ha_lt_τ le_rfl
        (q := truncatedWindowedSource Src n a hi) hq_int
        hCsrc_nonneg hwin_sup x (hg_int x)
  have hRhs_nonneg :
      0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (τ - a) * DT.M
          + Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * (2 * Real.sqrt (τ - a))
            * truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    exact add_nonneg
      (mul_nonneg
        (div_nonneg hK_nonneg (Real.sqrt_nonneg _)) hM_nonneg)
      (mul_nonneg
        (mul_nonneg hK_nonneg
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
        hCsrc_nonneg)
  by_cases hxIoo : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [hsplit x hxIoo]
    exact (abs_add_le _ _).trans (add_le_add hhom hduh)
  · have hzero :
        deriv (intervalDomainLift (U (n + 1) τ)) x = 0 :=
      intervalDomainLift_deriv_eq_zero_off_Ioo (U (n + 1) τ) hxIoo
    rw [hzero, abs_zero]
    exact hRhs_nonneg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem gradDuhamel_left_profile_source_bound
    {q : ℝ → ℝ → ℝ} {a τ M A_L A_F B_F chi lo : ℝ}
    (hM : 0 ≤ M) (hAL : 0 ≤ A_L) (hAF : 0 ≤ A_F) (hBF : 0 ≤ B_F)
    (hlo : 0 ≤ lo) (hcontr : truncLeftB B_F chi lo < 1)
    (ha_pos : 0 < a) (haτ : a < τ) (hτlo : τ ≤ lo)
    (hq_int : ∀ s, Integrable (q s) (intervalMeasure 1))
    (hsrc : ∀ s, a ≤ s → s ≤ τ → ∀ y : ℝ,
      |q s y| ≤ truncLeftSourceConst A_L A_F chi
        + truncLeftBeta B_F chi * truncLeftProfile M A_L A_F B_F chi lo s)
    (x : ℝ)
    (hg_int : IntervalIntegrable
      (fun s : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x)
      volume a τ) :
    |∫ s in a..τ, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x|
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (2 * Real.sqrt τ *
            (truncLeftSourceConst A_L A_F chi
              + truncLeftBeta B_F chi * truncLeftD M A_L A_F B_F chi lo)
            + truncLeftBeta B_F chi * truncLeftSingularC M * truncLeftKappa) := by
  have _ := hτlo
  set K : ℝ := Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant with hK
  set beta : ℝ := truncLeftBeta B_F chi with hbeta
  set C : ℝ := truncLeftSingularC M with hC
  set L0 : ℝ := truncLeftSourceConst A_L A_F chi with hL0
  set D : ℝ := truncLeftD M A_L A_F B_F chi lo with hD
  have hτ_pos : 0 < τ := ha_pos.trans haτ
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have ha_le_τ : a ≤ τ := haτ.le
  have hK_nonneg : 0 ≤ K := by
    rw [hK]
    exact Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hbeta_nonneg : 0 ≤ beta := by
    rw [hbeta, truncLeftBeta]
    exact mul_nonneg (abs_nonneg chi) hBF
  have hC_nonneg : 0 ≤ C := by
    rw [hC, truncLeftSingularC, ← hK]
    exact mul_nonneg hK_nonneg hM
  have hL0_nonneg : 0 ≤ L0 := by
    rw [hL0, truncLeftSourceConst]
    exact add_nonneg hAL (mul_nonneg (abs_nonneg chi) hAF)
  have hD_nonneg : 0 ≤ D := by
    rw [hD]
    exact truncLeftD_nonneg hM hAL hAF hBF hlo hcontr
  have hLD_nonneg : 0 ≤ L0 + beta * D :=
    add_nonneg hL0_nonneg (mul_nonneg hbeta_nonneg hD_nonneg)
  have hsub_int :
      IntervalIntegrable (fun s : ℝ => (τ - s) ^ (-(1 / 2) : ℝ))
        volume a τ := by
    refine (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half τ).mono_set ?_
    intro s hs
    rw [Set.uIcc_of_le ha_le_τ] at hs
    rw [Set.uIcc_of_le hτ_pos.le]
    exact ⟨ha_nonneg.trans hs.1, hs.2⟩
  have hbeta_int :
      IntervalIntegrable
        (fun s : ℝ => (τ - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ))
        volume a τ := by
    refine (left_beta_kernel_intervalIntegrable hτ_pos).mono_set ?_
    intro s hs
    rw [Set.uIcc_of_le ha_le_τ] at hs
    rw [Set.uIcc_of_le hτ_pos.le]
    exact ⟨ha_nonneg.trans hs.1, hs.2⟩
  have hdom_int :
      IntervalIntegrable
        (fun s : ℝ =>
          K * (τ - s) ^ (-(1 / 2) : ℝ)
            * (L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D)))
        volume a τ := by
    have hsplit_int :
        IntervalIntegrable
          (fun s : ℝ =>
            K * (L0 + beta * D) * (τ - s) ^ (-(1 / 2) : ℝ)
              + K * beta * C *
                ((τ - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)))
          volume a τ :=
      (hsub_int.const_mul (K * (L0 + beta * D))).add
        (hbeta_int.const_mul (K * beta * C))
    convert hsplit_int using 1
    ext s
    ring
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ τ := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hae :
      (fun s : ℝ =>
        |deriv (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x|)
        ≤ᵐ[volume.restrict (Set.Icc a τ)]
      (fun s : ℝ =>
        K * (τ - s) ^ (-(1 / 2) : ℝ)
          * (L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D))) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hne] with s hs_ne hs_mem
    have hs_a : a ≤ s := hs_mem.1
    have hs_τ : s ≤ τ := hs_mem.2
    have hs_pos : 0 < s := ha_pos.trans_le hs_a
    have hs0 : 0 ≤ s := hs_pos.le
    have hsτ_lt : s < τ := lt_of_le_of_ne hs_τ hs_ne
    have hslice_nonneg :
        0 ≤ L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D) := by
      exact add_nonneg hL0_nonneg
        (mul_nonneg hbeta_nonneg
          (add_nonneg (mul_nonneg hC_nonneg (Real.rpow_nonneg hs_pos.le _)) hD_nonneg))
    have hslice_sup :
        ∀ y : ℝ,
          |q s y| ≤ L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D) := by
      intro y
      have hprofile_eq :
          truncLeftProfile M A_L A_F B_F chi lo s =
            C * s ^ (-(1 / 2) : ℝ) + D := by
        rw [truncLeftProfile, ← hC, ← hD]
        rw [rpow_neg_half_eq_inv_sqrt hs_pos]
        ring
      calc
        |q s y|
            ≤ truncLeftSourceConst A_L A_F chi
                + truncLeftBeta B_F chi * truncLeftProfile M A_L A_F B_F chi lo s :=
              hsrc s hs_a hs_τ y
        _ = L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D) := by
              rw [hprofile_eq, hL0, hbeta]
    have hpt :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullCoupledDuhamel_grad_integrand_pointwise_bound
        hs0 hsτ_lt (hq_int s) hslice_nonneg hslice_sup x
    simpa [hK] using hpt
  have hdom_eq :
      (fun s : ℝ =>
        K * (τ - s) ^ (-(1 / 2) : ℝ)
          * (L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D)))
        =
      (fun s : ℝ =>
        K * (L0 + beta * D) * (τ - s) ^ (-(1 / 2) : ℝ)
          + K * beta * C *
            ((τ - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ))) := by
    funext s
    ring
  have hdom_eval :
      ∫ s in a..τ,
        K * (τ - s) ^ (-(1 / 2) : ℝ)
          * (L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D))
        =
      K * (L0 + beta * D) *
          (∫ s in a..τ, (τ - s) ^ (-(1 / 2) : ℝ))
        + K * beta * C *
          (∫ s in a..τ,
            (τ - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) := by
    rw [hdom_eq]
    rw [intervalIntegral.integral_add
      (hsub_int.const_mul (K * (L0 + beta * D)))
      (hbeta_int.const_mul (K * beta * C))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsub_bound :
      ∫ s in a..τ, (τ - s) ^ (-(1 / 2) : ℝ) ≤ 2 * Real.sqrt τ :=
    left_sub_kernel_interval_bound hτ_pos ha_nonneg ha_le_τ
  have hbeta_bound :
      ∫ s in a..τ,
          (τ - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)
        ≤ truncLeftKappa :=
    left_beta_kernel_interval_bound hτ_pos ha_nonneg ha_le_τ
  have hcoef₁ : 0 ≤ K * (L0 + beta * D) :=
    mul_nonneg hK_nonneg hLD_nonneg
  have hcoef₂ : 0 ≤ K * beta * C :=
    mul_nonneg (mul_nonneg hK_nonneg hbeta_nonneg) hC_nonneg
  calc
    |∫ s in a..τ, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x|
        ≤ ∫ s in a..τ,
            |deriv (fun z : ℝ => intervalFullSemigroupOperator (τ - s) (q s) z) x| :=
          intervalIntegral.abs_integral_le_integral_abs ha_le_τ
    _ ≤ ∫ s in a..τ,
          K * (τ - s) ^ (-(1 / 2) : ℝ)
            * (L0 + beta * (C * s ^ (-(1 / 2) : ℝ) + D)) :=
          intervalIntegral.integral_mono_ae_restrict ha_le_τ hg_int.abs hdom_int hae
    _ = K * (L0 + beta * D) *
          (∫ s in a..τ, (τ - s) ^ (-(1 / 2) : ℝ))
        + K * beta * C *
          (∫ s in a..τ,
            (τ - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) := hdom_eval
    _ ≤ K * (L0 + beta * D) * (2 * Real.sqrt τ)
        + K * beta * C * truncLeftKappa := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hsub_bound hcoef₁)
            (mul_le_mul_of_nonneg_left hbeta_bound hcoef₂)
    _ = K *
        (2 * Real.sqrt τ * (L0 + beta * D) + beta * C * truncLeftKappa) := by
          ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t) in
/-- Successor step for the left Volterra profile on `(0, lo]`.

The restart point is first kept at `a > 0`, where the existing restart/IBP split
supplies the derivative identity and integrability.  The Duhamel leg is bounded
with the singular source envelope `L0 + beta * (C / sqrt s + D)`, and then
`a → 0+` removes the artificial homogeneous restart loss. -/
theorem truncatedConjugatePicardIter_succ_left_profile
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F lo : ℝ}
    (hAL_nonneg : 0 ≤ A_L) (hAF_nonneg : 0 ≤ A_F)
    (hBF_nonneg : 0 ≤ B_F)
    (hlo_pos : 0 < lo) (hloT : lo ≤ DT.T)
    (hcontr : truncLeftB B_F p.χ₀ lo < 1) :
    ∀ n : ℕ,
      (∀ (a τ' : ℝ), 0 < a → a < τ' → τ' ≤ lo →
        Measurable (Function.uncurry (truncatedWindowedSource Src n a τ'))) →
      (∀ s, 0 < s → s ≤ lo →
        Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
          (truncatedChemFluxLifted p (U n s))) →
      (∀ s, 0 < s → s ≤ lo → ∀ y : ℝ,
        |Src n s y| ≤ truncLeftSourceConst A_L A_F p.χ₀
          + truncLeftBeta B_F p.χ₀
            * truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo s) →
      IterGradLeftProfile U DT.M A_L A_F B_F p.χ₀ lo (n + 1) := by
  intro n hsource_meas hflux_reg hsrc τ hτ_pos hτlo
  have hτT : τ ≤ DT.T := hτlo.trans hloT
  have hM_nonneg : 0 ≤ DT.M := le_of_lt DT.hM
  have hlo_nonneg : 0 ≤ lo := hlo_pos.le
  have hK_nonneg :
      0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hbeta_nonneg : 0 ≤ truncLeftBeta B_F p.χ₀ := by
    unfold truncLeftBeta
    exact mul_nonneg (abs_nonneg p.χ₀) hBF_nonneg
  have hD_nonneg :
      0 ≤ truncLeftD DT.M A_L A_F B_F p.χ₀ lo :=
    truncLeftD_nonneg hM_nonneg hAL_nonneg hAF_nonneg hBF_nonneg hlo_nonneg hcontr
  have hprofile_nonneg :
      ∀ s, 0 ≤ s →
        0 ≤ truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo s := by
    intro s hs
    unfold truncLeftProfile truncLeftSingularC
    exact add_nonneg
      (div_nonneg (mul_nonneg hK_nonneg hM_nonneg) (Real.sqrt_nonneg _))
      hD_nonneg
  have hflat_source :
      ∀ a, 0 < a → a ≤ τ →
        ∀ s, a ≤ s → s ≤ τ → ∀ y : ℝ,
          |Src n s y| ≤
            truncWindowSourceCL A_L A_F B_F p.χ₀
              (truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a) := by
    intro a ha_pos haτ_le s has hsτ y
    have hs_pos : 0 < s := ha_pos.trans_le has
    have hslo : s ≤ lo := hsτ.trans hτlo
    have hsrc_s := hsrc s hs_pos hslo y
    have hmono :
        truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo s
          ≤ truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a :=
      truncLeftProfile_anti_mono_time
        (M := DT.M) (A_L := A_L) (A_F := A_F) (B_F := B_F)
        (chi := p.χ₀) (lo := lo) hM_nonneg ha_pos has
    calc
      |Src n s y|
          ≤ truncLeftSourceConst A_L A_F p.χ₀
              + truncLeftBeta B_F p.χ₀
                * truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo s := hsrc_s
      _ ≤ truncLeftSourceConst A_L A_F p.χ₀
              + truncLeftBeta B_F p.χ₀
                * truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a := by
            linarith [mul_le_mul_of_nonneg_left hmono hbeta_nonneg]
      _ = truncWindowSourceCL A_L A_F B_F p.χ₀
              (truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a) := by
            simp [truncWindowSourceCL, truncLeftSourceConst, truncLeftBeta]
            ring
  refine ⟨fun x => ?_, ?_⟩
  · have hrestart_bound :
        ∀ a, 0 < a → a < τ →
          |deriv (intervalDomainLift (U (n + 1) τ)) x|
            ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                / Real.sqrt (τ - a) * DT.M
              + truncLeftD DT.M A_L A_F B_F p.χ₀ lo := by
      intro a ha_pos haτ
      have haτ_le : a ≤ τ := haτ.le
      have hτa_pos : 0 < τ - a := sub_pos.mpr haτ
      have hG_nonneg :
          0 ≤ truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a :=
        hprofile_nonneg a ha_pos.le
      have hsrc_flat := hflat_source a ha_pos haτ_le
      rcases truncatedConjugatePicardIter_succ_restart_gradient_split
          (p := p) (u₀ := u₀) DT U hU Src hSrc
          (A_L := A_L) (A_F := A_F) (B_F := B_F)
          (a := a) (hi := τ)
          (G := truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a)
          (τ := τ)
          hAL_nonneg hAF_nonneg hBF_nonneg hG_nonneg
          ha_pos haτ le_rfl hτT n hsrc_flat
          (hsource_meas a τ ha_pos haτ hτlo)
          (fun s has hsτ => hflux_reg s (ha_pos.trans_le has) (hsτ.trans hτlo)) with
        ⟨hrestart_meas, hrestart_abs, hq_int, hg_int, hsplit, _hdiff⟩
      have hD_step :
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
              (2 * Real.sqrt τ *
                (truncLeftSourceConst A_L A_F p.χ₀
                  + truncLeftBeta B_F p.χ₀
                    * truncLeftD DT.M A_L A_F B_F p.χ₀ lo)
                + truncLeftBeta B_F p.χ₀ * truncLeftSingularC DT.M * truncLeftKappa)
            ≤ truncLeftD DT.M A_L A_F B_F p.χ₀ lo :=
        truncLeftD_step_bound
          (M := DT.M) (A_L := A_L) (A_F := A_F) (B_F := B_F)
          (chi := p.χ₀) (lo := lo) (τ := τ)
          hM_nonneg hAL_nonneg hAF_nonneg hBF_nonneg
          hlo_nonneg hτ_pos.le hτlo hcontr
      have hhom :
          |deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - a)
                  (intervalDomainLift (U (n + 1) a)) z) x|
            ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                / Real.sqrt (τ - a) * DT.M := by
        have h :=
          intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
            hτa_pos hrestart_meas hrestart_abs x
        calc
          |deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - a)
                  (intervalDomainLift (U (n + 1) a)) z) x|
              ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                  * (τ - a) ^ (-(1 / 2) : ℝ) * DT.M := h
          _ = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                  / Real.sqrt (τ - a) * DT.M := by
                rw [rpow_neg_half_eq_inv_sqrt hτa_pos]
                ring
      have hduh :
          |∫ s in a..τ, deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - s)
                  (truncatedWindowedSource Src n a τ s) z) x|
            ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
                (2 * Real.sqrt τ *
                  (truncLeftSourceConst A_L A_F p.χ₀
                    + truncLeftBeta B_F p.χ₀
                      * truncLeftD DT.M A_L A_F B_F p.χ₀ lo)
                  + truncLeftBeta B_F p.χ₀ * truncLeftSingularC DT.M * truncLeftKappa) := by
        refine gradDuhamel_left_profile_source_bound
          (q := truncatedWindowedSource Src n a τ)
          (M := DT.M) (A_L := A_L) (A_F := A_F) (B_F := B_F)
          (chi := p.χ₀) (lo := lo)
          hM_nonneg hAL_nonneg hAF_nonneg hBF_nonneg hlo_nonneg hcontr
          ha_pos haτ hτlo hq_int ?_ x (hg_int x)
        intro s has hsτ y
        have hs_pos : 0 < s := ha_pos.trans_le has
        have hslo : s ≤ lo := hsτ.trans hτlo
        have hswin : a ≤ s ∧ s ≤ τ := ⟨has, hsτ⟩
        simpa [truncatedWindowedSource, hswin] using hsrc s hs_pos hslo y
      by_cases hxIoo : x ∈ Set.Ioo (0 : ℝ) 1
      · rw [hsplit x hxIoo]
        have hsum :=
          (abs_add_le
            (deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - a)
                  (intervalDomainLift (U (n + 1) a)) z) x)
            (∫ s in a..τ, deriv
              (fun z : ℝ =>
                intervalFullSemigroupOperator (τ - s)
                  (truncatedWindowedSource Src n a τ s) z) x)).trans
            (add_le_add hhom hduh)
        exact hsum.trans (by linarith [hD_step])
      · have hzero :
            deriv (intervalDomainLift (U (n + 1) τ)) x = 0 :=
          intervalDomainLift_deriv_eq_zero_off_Ioo (U (n + 1) τ) hxIoo
        have hhom_nonneg :
            0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
                / Real.sqrt (τ - a) * DT.M := by
          exact mul_nonneg
            (div_nonneg hK_nonneg (Real.sqrt_nonneg _)) hM_nonneg
        rw [hzero, abs_zero]
        exact add_nonneg hhom_nonneg hD_nonneg
    have hlimit :=
      left_hom_restart_limit_bound
        (K := Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant)
        (M := DT.M) (τ := τ)
        (D := truncLeftD DT.M A_L A_F B_F p.χ₀ lo)
        (R := |deriv (intervalDomainLift (U (n + 1) τ)) x|)
        hτ_pos hrestart_bound
    calc
      |deriv (intervalDomainLift (U (n + 1) τ)) x|
          ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              / Real.sqrt τ * DT.M
            + truncLeftD DT.M A_L A_F B_F p.χ₀ lo := hlimit
      _ = truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo τ := by
            unfold truncLeftProfile truncLeftSingularC
            ring
  · let a0 : ℝ := τ / 2
    have ha0_pos : 0 < a0 := by
      dsimp [a0]
      linarith
    have ha0τ : a0 < τ := by
      dsimp [a0]
      linarith
    have hG0_nonneg :
        0 ≤ truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a0 :=
      hprofile_nonneg a0 ha0_pos.le
    have hsrc_flat0 := hflat_source a0 ha0_pos ha0τ.le
    rcases truncatedConjugatePicardIter_succ_restart_gradient_split
        (p := p) (u₀ := u₀) DT U hU Src hSrc
        (A_L := A_L) (A_F := A_F) (B_F := B_F)
        (a := a0) (hi := τ)
        (G := truncLeftProfile DT.M A_L A_F B_F p.χ₀ lo a0)
        (τ := τ)
        hAL_nonneg hAF_nonneg hBF_nonneg hG0_nonneg
        ha0_pos ha0τ le_rfl hτT n hsrc_flat0
        (hsource_meas a0 τ ha0_pos ha0τ hτlo)
        (fun s has hsτ => hflux_reg s (ha0_pos.trans_le has) (hsτ.trans hτlo)) with
      ⟨_, _, _, _, _, hdiff⟩
    exact hdiff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Successor truncated Picard iterate affine gradient step on a positive window.

Analytic content: restart the B-form Duhamel map at time `a`; rewrite the
conjugate-kernel leg by `intervalConjugateKernelOperator_eq_semigroup_deriv`;
differentiate the homogeneous and Duhamel legs; bound the homogeneous restart
piece by the full-kernel gradient estimate and the source piece by
`gradDuhamel_shifted_sup_bound`. -/
theorem truncatedConjugatePicardIter_succ_window_gradient
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    (U : ℕ → ℝ → intervalDomainPoint → ℝ)
    (hU : ∀ n s, U n s = truncatedConjugatePicardIter p u₀ n s)
    (Src : ℕ → ℝ → ℝ → ℝ)
    (hSrc : ∀ n s y,
      Src n s y =
        truncatedLogisticLifted p (U n s) y
          - p.χ₀ * deriv (truncatedChemFluxLifted p (U n s)) y)
    {A_L A_F B_F a lo hi G : ℝ}
    (_hAL_nonneg : 0 ≤ A_L) (_hAF_nonneg : 0 ≤ A_F)
    (_hBF_nonneg : 0 ≤ B_F) (_hG_nonneg : 0 ≤ G)
    (ha_pos : 0 < a) (_ha_lt_lo : a < lo)
    (_hlo_le_hi : lo ≤ hi) (_hhiT : hi ≤ DT.T) :
    ∀ n : ℕ,
      (∀ (τ' : ℝ), 0 < a → a < τ' → τ' ≤ hi →
        Measurable (Function.uncurry (truncatedWindowedSource Src n a τ'))) →
      (∀ s, a ≤ s → s ≤ hi →
        Chemotaxis.Paper2.IntervalConjugateKernelIBP.IntervalIBPRegularity
          (truncatedChemFluxLifted p (U n s))) →
      (∀ s, a ≤ s → s ≤ hi → ∀ y : ℝ,
        |Src n s y| ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G) →
        IterGradOnWindow U lo hi (n + 1)
          (truncWindowAffine DT.M A_L A_F B_F p.χ₀ a lo hi G) := by
  -- The hypotheses `hU` and `hSrc` identify the abstract wiring variables with
  -- the actual truncated Picard iterates and the post-IBP source.
  intro n hsource_meas hflux_reg hsrc τ hτlo hτhi
  have hK_nonneg :
      0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hM_nonneg : 0 ≤ DT.M := le_of_lt DT.hM
  have hCsrc_nonneg :
      0 ≤ truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    unfold truncWindowSourceCL
    exact add_nonneg _hAL_nonneg
      (mul_nonneg (abs_nonneg p.χ₀)
        (add_nonneg _hAF_nonneg (mul_nonneg _hBF_nonneg _hG_nonneg)))
  have hlo_a_pos : 0 < lo - a := sub_pos.mpr _ha_lt_lo
  have hτa : a < τ := lt_of_lt_of_le _ha_lt_lo hτlo
  have hτ_a_pos : 0 < τ - a := sub_pos.mpr hτa
  have hlo_a_le_τ_a : lo - a ≤ τ - a := sub_le_sub_right hτlo a
  have hτ_a_le_hi_a : τ - a ≤ hi - a := sub_le_sub_right hτhi a
  have hτT : τ ≤ DT.T := hτhi.trans _hhiT
  have hraw :=
    truncatedConjugatePicardIter_succ_restart_gradient_raw
      (p := p) (u₀ := u₀) DT U hU Src hSrc
      (A_L := A_L) (A_F := A_F) (B_F := B_F)
      (a := a) (hi := τ) (G := G) (τ := τ)
      _hAL_nonneg _hAF_nonneg _hBF_nonneg _hG_nonneg
      ha_pos hτa le_rfl hτT n
      (fun s has hsτ y => hsrc s has (hsτ.trans hτhi) y)
      (hsource_meas τ ha_pos hτa hτhi)
      (fun s has hsτ => hflux_reg s has (hsτ.trans hτhi))
  refine ⟨fun x => ?_, hraw.2⟩
  have hhom :
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          / Real.sqrt (τ - a) * DT.M
        ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (lo - a) * DT.M := by
    calc
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          / Real.sqrt (τ - a) * DT.M
          = (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * DT.M) / Real.sqrt (τ - a) := by ring
      _ ≤ (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
              * DT.M) / Real.sqrt (lo - a) :=
            div_le_div_of_nonneg_left (mul_nonneg hK_nonneg hM_nonneg)
              (Real.sqrt_pos_of_pos hlo_a_pos)
              (Real.sqrt_le_sqrt hlo_a_le_τ_a)
      _ = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (lo - a) * DT.M := by ring
  have hduh :
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * (2 * Real.sqrt (τ - a))
          * truncWindowSourceCL A_L A_F B_F p.χ₀ G
        ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * (2 * Real.sqrt (hi - a))
            * truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
    have hsqrt : Real.sqrt (τ - a) ≤ Real.sqrt (hi - a) :=
      Real.sqrt_le_sqrt hτ_a_le_hi_a
    have hfactor :
        0 ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * 2 * truncWindowSourceCL A_L A_F B_F p.χ₀ G := by
      exact mul_nonneg (mul_nonneg hK_nonneg (by norm_num)) hCsrc_nonneg
    calc
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * (2 * Real.sqrt (τ - a))
          * truncWindowSourceCL A_L A_F B_F p.χ₀ G
          =
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * 2 * truncWindowSourceCL A_L A_F B_F p.χ₀ G)
            * Real.sqrt (τ - a) := by ring
      _ ≤
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * 2 * truncWindowSourceCL A_L A_F B_F p.χ₀ G)
            * Real.sqrt (hi - a) :=
          mul_le_mul_of_nonneg_left hsqrt hfactor
      _ =
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * (2 * Real.sqrt (hi - a))
          * truncWindowSourceCL A_L A_F B_F p.χ₀ G := by ring
  calc
    |deriv (intervalDomainLift (U (n + 1) τ)) x|
        ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (τ - a) * DT.M
          + Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * (2 * Real.sqrt (τ - a))
            * truncWindowSourceCL A_L A_F B_F p.χ₀ G := hraw.1 x
    _ ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            / Real.sqrt (lo - a) * DT.M
          + Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
            * (2 * Real.sqrt (hi - a))
            * truncWindowSourceCL A_L A_F B_F p.χ₀ G := add_le_add hhom hduh
    _ = truncWindowAffine DT.M A_L A_F B_F p.χ₀ a lo hi G := by
      unfold truncWindowAffine truncWindowA truncWindowB truncWindowSourceCL
      ring
end Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
end
end


