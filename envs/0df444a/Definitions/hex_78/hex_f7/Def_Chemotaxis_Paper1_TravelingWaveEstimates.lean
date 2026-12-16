-- Prove2me | Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
-- name    : Chemotaxis_Paper1_TravelingWaveEstimates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:10.132315+00:00
-- url     : https://prove2.me/theorems/78f7be7a-ea55-504a-b07b-fbb726d47d95
-- title:
--   Resolvent bound for the frozen signal, subsolution thresholds, and the existence, stability and global-solvability statements for chemotaxis traveling waves with logistic growth
-- statement:
--   Keep the setting of the one-dimensional chemotaxis system with logistic growth
--   $$u_t=u_{xx}-\chi\,(u^mv_x)_x+u(1-u^\alpha),\qquad v_{xx}-v+u^\gamma=0,$$
--   with parameters $m,\alpha,\gamma\ge1$ and $\chi\in\mathbb R$. For $c\ge2$ let $\kappa(c)=(c-\sqrt{c^2-4})/2$ be the smaller root of $\kappa^2-c\kappa+1=0$, put $\chi^*=\min\{1,(2m+2\gamma)/(m^2+m+2\gamma)\}$, and let $c_*=\max\{\tfrac1m+m,\ \tfrac1s+s\}$ with $s=\sqrt{m\gamma|\chi|+\gamma^2|\chi|+\gamma^2}$. For a bounded continuous nonnegative $u$ let $V_u=\tfrac12\int e^{-|x-y|}u(y)^\gamma\,dy$ be the frozen signal. The frozen wave operator $\mathcal F_{c,u}[W]=W''+cW'-\chi(W^mV_u')'+W(1-W^\alpha)$ and the expanded-form wave operator $\mathcal P_{c,u}[W]=W''+cW'-\chi mW^{m-1}V_u'W'+W\big(1-\chi W^{m-1}V_u-(W^\alpha-\chi W^{m+\gamma-1})\big)$ are the ones used below. Furthermore $\overline U_{\kappa,M}(x)=\min\{M,e^{-\kappa x}\}$ is the upper barrier, $\underline U_{\kappa,\tilde\kappa,D}(x)=e^{-\kappa x}-De^{-\tilde\kappa x}$ the raw lower barrier with the zero point $x_-=\ln D/(\tilde\kappa-\kappa)$, and $\mathcal E_{\kappa,M}$ the family of bounded continuous $u$ with $0\le u\le\overline U_{\kappa,M}$. A function $W$ is a frozen subsolution on a set $S$ if $\mathcal F_{c,u}[W]\ge0$ on $S$, and a frozen supersolution if $\mathcal F_{c,u}[W]\le0$ everywhere.
--
--   Definitions of constants and thresholds. For $M,\kappa,\tilde\kappa,m,\gamma\in\mathbb R$ put $P=m(\tilde\kappa+\kappa)+1$ and
--   $$K=\begin{cases}P\,(M^\gamma+\tfrac34),&\gamma\kappa=1,\\[2pt] P\,\dfrac1{1-\gamma^2\kappa^2},&\gamma\kappa<1,\\[2pt] P\,M^\gamma\,\dfrac{\kappa^2\gamma^2-1+\gamma\kappa}{\kappa^2\gamma^2-1},&\gamma\kappa>1.\end{cases}$$
--   The threshold for the coefficient of the second exponential in the lower barrier is
--   $$D_{\mathrm{thr}}=\frac{1+|\chi|\,K}{c\tilde\kappa-\tilde\kappa^2-1},$$
--   and the threshold for constant subsolutions is
--   $$d_{\mathrm{thr}}=\min\Big\{\frac1{1+|\chi|},\ \Big(\frac{\kappa}{\tilde\kappa D}\Big)^{\kappa/(\tilde\kappa-\kappa)}\Big(1-\frac\kappa{\tilde\kappa}\Big)\Big\}.$$
--   The truncated bound $M_\chi$ for the upper level is $1$ if $\chi\le0$ and $(1/(1-\chi))^{1/\alpha}$ if $\chi>0$. Using it, the logarithmic-derivative bound is
--   $$\Lambda=\frac12\Big(c+|\chi|mM_\chi^{m+\gamma-1}+\sqrt{\big(c+|\chi|mM_\chi^{m+\gamma-1}\big)^2+4|\chi|M_\chi^{m+\gamma-1}+4M_\chi^\alpha}\Big),$$
--   the auxiliary constant is $M'=|\chi|M_\chi^{m+\gamma}+M_\chi^{1+\alpha}$, and for a real exponent $\sigma$ the quantity $|\chi|^\sigma$ is the real power, not the product $|\chi|\sigma$. The strengthened speed condition on $c$ is
--   $$c>\max\Big\{\gamma+|\chi|^\sigma+\frac1{\gamma+|\chi|^\sigma},\ \ m|\chi|M_\chi^{m+\gamma-1}+|\chi|^\sigma\Big\}.$$
--   The baseline speed is $1+|\chi|^{1/6}+(1+|\chi|^{1/6})^{-1}$. A threshold family $\chi\mapsto c^{**}(\chi)$ is said to satisfy the asymptotic relation at $\chi\to0$ if there are $A>0$ and $\delta>0$ with $|c^{**}(\chi)-(\gamma+\gamma^{-1})|\le A|\chi|^{1/6}$ whenever $|\chi|<\delta$. The stable parameter regime is the set of parameters with either $\chi<0$ and $\alpha\le m+\gamma-1$, or $0\le\chi<\chi^*$ and $\alpha=m+\gamma-1$.
--
--   Definitions of barriers and trapping. The scaled upper barrier is $\widetilde U_{\kappa,M}(x)=\min\{M,Me^{-\kappa x}\}$. A time-dependent function $u$ lies in the finite-time trapping set for $T>0$ if for every $t\in[0,T]$ the function $u(t,\cdot)$ is bounded continuous and $0\le u(t,x)\le\widetilde U_{\kappa,M}(x)$ for all $x$. A profile $U$ has the upper tail bound if $0<U(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$ for all $x$, and the strict upper tail bound if the inequality $\le$ is replaced by $<$. A profile has vanishing derivative at both ends if $U'(x)\to0$ as $x\to-\infty$ and as $x\to+\infty$. For a traveling-wave pair $(U,V)$ the regularity requirements are that $U$ is continuous and differentiable with continuous and differentiable $U'$, that $U'\to0$ at both ends, that $V$ is differentiable with differentiable $V'$, that $V\ge0$ and that $|V|\le M_\chi^\gamma$ and $|V'|\le M_\chi^\gamma$ everywhere. Finally, a concrete profile $y\mapsto\overline U_{1/2,1}(y)\min\{1,|y+1|\}$ and the parameter set $(m,\alpha,\gamma,\chi)=(1,1,1,-1)$ are defined, the profile vanishing at $y=-1$ and lying below $\overline U_{1/2,1}$.
--
--   Statements formulated as propositions. The following are only formulated here and are not asserted. The first proposition concerns the frozen supersolution property of the upper barrier. It says that in the regime $\chi\le0$ and $\alpha\le m+\gamma-1$, for all $\kappa\in(0,1)$, $M\ge1$, $c=\kappa+\kappa^{-1}$ and every $u\in\mathcal E_{\kappa,M}$, the barrier $\overline U_{\kappa,M}$ is a frozen supersolution, and that the same holds in the regime $0\le\chi<\chi^*$, $\alpha=m+\gamma-1$ for all $\kappa\in(0,1)$ and $M\ge1$ with $(1/(1-\chi))^{1/\alpha}\le M$. The second proposition concerns subsolutions. It says that for all parameters, all $\kappa\in(0,1)$, all $\tilde\kappa$ with $\kappa<\tilde\kappa\le\min\{(1+\alpha)\kappa,\ m\kappa+\tfrac12,\ 1\}$, all $M\ge1$ and $c=\kappa+\kappa^{-1}$, and all $D>D_{\mathrm{thr}}$, for every $u\in\mathcal E_{\kappa,M}$ the raw lower barrier is a frozen subsolution on $(x_-,\infty)$ and every constant $d$ with $0<d\le d_{\mathrm{thr}}$ is a frozen subsolution on all of $\mathbb R$. The third proposition is an algebraic speed implication, namely that for every parameter set, every $c$ and every $\sigma>0$ with $\chi\ne0$, the strengthened speed condition implies $\gamma+\gamma^{-1}<c$.
--
--   The fourth proposition is a weighted energy estimate. For $\gamma,M\ge1$ and $\eta\in(0,1)$, and for bounded continuous $u_1,u_2$ with values in $[0,M]$ such that $e^{2\eta x}|u_2-u_1|^2$ is integrable, put $v=\Psi_{1,1}[u_2^\gamma-u_1^\gamma]$, $\mathcal U=e^{\eta x}(u_2-u_1)$ and $\mathcal V=e^{\eta x}v$. Then
--   $$\int|\mathcal V|^2\le\frac{\gamma^2M^{2(\gamma-1)}}{(1-\eta)^2}\int|\mathcal U|^2,\qquad\int|\mathcal V'|^2\le\frac{\gamma^2M^{2(\gamma-1)}}{1-\eta^2}\int|\mathcal U|^2.$$
--
--   The fifth proposition is global solvability. For $\chi\le0$ and every datum $u_0$ that is bounded, uniformly continuous and nonnegative there is a pair $(u,v)$ that is a global nonnegative Cauchy solution from $u_0$ such that $u(t,x)\le\max\{1,M\}$ for all $t\ge0$ and $x$ whenever $u_0\le M$, and $\limsup u\le1$ uniformly. For $\chi>0$ with $\alpha>m+\gamma-1$, or with $0<\chi<\min\{\frac{m+\gamma-1}{2m-1},\frac{m+\gamma-1}{\gamma-1}\}$ and $\alpha=m+\gamma-1$ (a quotient with zero denominator being read as zero), for every such $u_0$ there is such a global nonnegative Cauchy solution that is uniformly eventually bounded, with $\limsup u\le(1/(1-\chi))^{1/\alpha}$ uniformly when $0<\chi<1$.
--
--   The sixth proposition is stability of the constant state. For $\chi\le0$, and also for $0<\chi<\frac12$ with $m+\gamma-1\le\alpha$, every bounded uniformly continuous uniformly positive datum $u_0\ge0$ gives a global Cauchy solution $(u,v)$, positive for $t>0$, that converges uniformly to the constant $1$.
--
--   The seventh proposition is existence of traveling waves. For $\alpha\le m+\gamma-1$, $\chi\le0$ and every $c>c_*$ there is a monotone traveling wave $(U,V)$ of speed $c$ with $0<U(x)<\max\{1,e^{-\kappa(c)x}\}$ and with the right tail asymptotic with every exponent $\kappa_1$ satisfying $\kappa(c)<\kappa_1<\min\{(1+\alpha)\kappa(c),\,m\kappa(c)+\frac12,\,1\}$. For $\alpha=m+\gamma-1$, $0\le\chi<\min\{\frac12,\chi^*\}$ and every $c>2$ there is a traveling wave of speed $c$ with $0<U<\min\{(1/(1-\chi))^{1/\alpha},e^{-\kappa(c)x}\}$ and the same right tail asymptotic for these exponents.
--
--   Auxiliary facts, exponential integrals. Suppose $\kappa,\gamma>0$, $\gamma\kappa<1$, and $u^\gamma(y)\le e^{-\gamma\kappa y}$ for all $y$. If $y\mapsto e^{y}u(y)^\gamma$ is integrable on $(-\infty,x]$ then $\int_{-\infty}^xe^{y}u(y)^\gamma\,dy\le e^{(1-\gamma\kappa)x}/(1-\gamma\kappa)$. If $y\mapsto e^{-y}u(y)^\gamma$ is integrable on $(x,\infty)$ then $\int_x^\infty e^{-y}u(y)^\gamma\,dy\le e^{-(1+\gamma\kappa)x}/(1+\gamma\kappa)$. Also $(e^{-\kappa x})^m=e^{-m\kappa x}$.
--
--   Auxiliary facts, the resolvent bound. Let $\kappa>0$, $\gamma\kappa<1$, $\kappa m\le1$, $M\ge1$ and $u\in\mathcal E_{\kappa,M}$. Then for every $x$
--   $$-\kappa mV_u'(x)+V_u(x)\le\frac{1+m\gamma\kappa^2}{1-\gamma^2\kappa^2}\,e^{-\gamma\kappa x}.$$
--
--   Auxiliary facts, dominance and nonpositivity on the exponential region. The next two statements are conditional. Let $\kappa>0$, $\gamma\kappa<1$, $\kappa m\le1$, $\chi\le0$, $M\ge1$, $u\in\mathcal E_{\kappa,M}$, $x\in\mathbb R$, put $E=e^{-\kappa x}$ and $C=(1+m\gamma\kappa^2)/(1-\gamma^2\kappa^2)$, and assume the gap inequality $-\chi E^m(CE^\gamma-E^\gamma)\le E\cdot E^\alpha$. Then
--   $$-\chi mE^{m-1}V_u'(x)(-\kappa E)+E\big(-\chi E^{m-1}V_u(x)+\chi E^{m+\gamma-1}\big)\le E\cdot E^\alpha.$$
--   Next let $\chi\le0$, $\alpha\le m+\gamma-1$, $\kappa\in(0,1)$, $\gamma\kappa<1$, $\kappa m\le1$, $M\ge1$, $c=\kappa+\kappa^{-1}$ and assume
--   $$\frac{|\chi|(1+m\gamma\kappa^2)}{1-\gamma^2\kappa^2}M^{m+\gamma-\alpha-1}\le1+|\chi|M^{m+\gamma-\alpha-1}.$$
--   Then for every $u\in\mathcal E_{\kappa,M}$ and every $x$ with $e^{-\kappa x}<M$ one has $\mathcal P_{c,u}[\overline U_{\kappa,M}](x)\le0$. Under the same hypotheses, for every $u\in\mathcal E_{\kappa,M}$ one has $\mathcal P_{c,u}[\overline U_{\kappa,M}](x)\le0$ at every $x$ with $e^{-\kappa x}\ne M$. The interface points $e^{-\kappa x}=M$ are excluded.
--
--   Auxiliary facts, the quantity $M_\chi$ and the speed. One has $M_\chi=1$ when $\chi\le0$, and $M_\chi=(1/(1-\chi))^{1/\alpha}$ when $\chi>0$ and also when $0\le\chi<1$. If $\chi<1$ then $M_\chi>0$, and if $0\le\chi<1$ then $M_\chi\ge1$. If $c>2$, $\gamma\ge1$ and $\gamma+\gamma^{-1}<c$, then $\gamma\kappa(c)<1$. A profile with the upper tail bound is positive and bounded above by $M_\chi$. If $M_\chi>0$ then $M'\ge0$, and $|\chi|^\sigma\ge0$ for every real $\sigma$. In the stable parameter regime one has $\chi<1$ and hence $M_\chi>0$.
--
--   The present bundle supplies the quantitative ingredients of the construction of traveling waves by comparison with barriers. Its established content is the exponential estimate of the frozen signal through the resolvent bound, the reduction of the frozen supersolution inequality for the upper barrier on the exponential region to an explicit gap inequality, and the verification of that inequality away from the interface point under an explicit smallness condition on $M$. Its remaining content consists of explicit thresholds for the lower barriers and constant subsolutions, the fixed vocabulary of tail bounds, regularity and stable regimes, and the precise formulation of the existence, stability, global-solvability, supersolution, subsolution and weighted energy statements, which are only formulated as propositions.
-- source:
--   Chemotaxis/Paper1/TravelingWaveEstimates.lean, lines 32-3634, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
def subsolutionK (M κ κtilde m gamma : ℝ) : ℝ :=
  let prefactor := m * (κtilde + κ) + 1
  if gamma * κ = 1 then
    prefactor * (M ^ gamma + 3 / 4)
  else if gamma * κ < 1 then
    prefactor * (1 / (1 - gamma ^ 2 * κ ^ 2))
  else
    prefactor *
      (M ^ gamma * (κ ^ 2 * gamma ^ 2 - 1 + gamma * κ) /
        (κ ^ 2 * gamma ^ 2 - 1))
def subsolutionDThreshold
    (χ M κ κtilde m gamma c : ℝ) : ℝ :=
  (1 + |χ| * subsolutionK M κ κtilde m gamma) /
    (c * κtilde - κtilde ^ 2 - 1)
def constantSubsolutionThreshold (χ κ κtilde D : ℝ) : ℝ :=
  min (1 / (1 + |χ|))
    ((κ / (κtilde * D)) ^ (κ / (κtilde - κ)) *
      (1 - κ / κtilde))
def Lemma_4_1 : Prop :=
  (∀ p : CMParams, p.χ ≤ 0 → p.α ≤ p.m + p.γ - 1 →
    ∀ κ M c : ℝ, 0 < κ → κ < 1 → 1 ≤ M → c = κ + κ⁻¹ →
      ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
        IsFrozenSuperSolution p c u (upperBarrier κ M)) ∧
  (∀ p : CMParams, 0 ≤ p.χ → p.χ < chiStar p →
    p.α = p.m + p.γ - 1 →
    ∀ κ M c : ℝ, 0 < κ → κ < 1 → 1 ≤ M →
      (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M → c = κ + κ⁻¹ →
      ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
        IsFrozenSuperSolution p c u (upperBarrier κ M))
/-- A concrete trap-set profile used to test the negative-χ plateau branch of
Lemma 4.1.  It lies below `upperBarrier (1/2) 1`, vanishes at `x = -1`, but is
positive nearby. -/
def lemma41CounterexampleProfile : ℝ → ℝ :=
  fun y => upperBarrier (1 / 2) 1 y * min 1 |y + 1|
def lemma41CounterexampleParams : CMParams :=
  { m := 1
    α := 1
    γ := 1
    χ := -1
    hm := by norm_num
    hα := by norm_num
    hγ := by norm_num }
theorem expDecay_rpow_eq (κ m x : ℝ) :
    (expDecay κ x) ^ m = expDecay (m * κ) x := by
  unfold expDecay
  rw [← Real.exp_mul]
  congr 1; ring
theorem setIntegral_Iic_exp_le_of_rpow_le
    {κ : ℝ} {u : ℝ → ℝ} {γ : ℝ}
    (_hκ : 0 < κ) (_hγ : 0 < γ) (hγκ : γ * κ < 1)
    (hu_exp : ∀ y, (u y) ^ γ ≤ Real.exp (-(γ * κ) * y))
    (x : ℝ)
    (hint : IntegrableOn (fun y => Real.exp (1 * y) * (u y) ^ γ) (Set.Iic x)) :
    ∫ y in Set.Iic x, Real.exp (1 * y) * (u y) ^ γ ≤
      Real.exp ((1 - γ * κ) * x) / (1 - γ * κ) := by
  have h1mgk : 0 < 1 - γ * κ := by linarith
  have hint_exp : IntegrableOn
      (fun y => Real.exp ((1 - γ * κ) * y)) (Set.Iic x) :=
    integrableOn_exp_mul_Iic h1mgk x
  calc ∫ y in Set.Iic x, Real.exp (1 * y) * (u y) ^ γ
      ≤ ∫ y in Set.Iic x, Real.exp ((1 - γ * κ) * y) := by
        apply MeasureTheory.setIntegral_mono hint hint_exp
        intro y
        calc Real.exp (1 * y) * (u y) ^ γ
            ≤ Real.exp (1 * y) * Real.exp (-(γ * κ) * y) :=
              mul_le_mul_of_nonneg_left (hu_exp y) (Real.exp_nonneg _)
          _ = Real.exp ((1 - γ * κ) * y) := by
              rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp ((1 - γ * κ) * x) / (1 - γ * κ) :=
        integral_exp_mul_Iic h1mgk x
theorem setIntegral_Ioi_exp_le_of_rpow_le
    {κ : ℝ} {u : ℝ → ℝ} {γ : ℝ}
    (_hκ : 0 < κ) (_hγ : 0 < γ) (hγκ : γ * κ < 1)
    (hu_exp : ∀ y, (u y) ^ γ ≤ Real.exp (-(γ * κ) * y))
    (x : ℝ)
    (hint : IntegrableOn (fun y => Real.exp (-1 * y) * (u y) ^ γ) (Set.Ioi x)) :
    ∫ y in Set.Ioi x, Real.exp (-1 * y) * (u y) ^ γ ≤
      Real.exp (-(1 + γ * κ) * x) / (1 + γ * κ) := by
  have _ := hγκ
  have h1pgk : 0 < 1 + γ * κ := by positivity
  have hneg : -(1 + γ * κ) < 0 := by linarith
  have hint_exp : IntegrableOn
      (fun y => Real.exp (-(1 + γ * κ) * y)) (Set.Ioi x) :=
    integrableOn_exp_mul_Ioi hneg x
  calc ∫ y in Set.Ioi x, Real.exp (-1 * y) * (u y) ^ γ
      ≤ ∫ y in Set.Ioi x, Real.exp (-(1 + γ * κ) * y) := by
        apply MeasureTheory.setIntegral_mono hint hint_exp
        intro y
        calc Real.exp (-1 * y) * (u y) ^ γ
            ≤ Real.exp (-1 * y) * Real.exp (-(γ * κ) * y) :=
              mul_le_mul_of_nonneg_left (hu_exp y) (Real.exp_nonneg _)
          _ = Real.exp (-(1 + γ * κ) * y) := by
              rw [← Real.exp_add]; congr 1; ring
    _ = -Real.exp (-(1 + γ * κ) * x) / (-(1 + γ * κ)) :=
        integral_exp_mul_Ioi hneg x
    _ = Real.exp (-(1 + γ * κ) * x) / (1 + γ * κ) := by
        field_simp
theorem chemotaxis_resolvent_bound
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (_hM : 1 ≤ M) (hu : InWaveTrapSet κ M u) (x : ℝ) :
    -κ * p.m * deriv (frozenElliptic p u) x +
        frozenElliptic p u x ≤
      (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2) *
        Real.exp (-(p.γ * κ) * x) := by
  have hγ_pos : 0 < p.γ := by linarith [p.hγ]
  have hγκ_pos : 0 < p.γ * κ := mul_pos hγ_pos hκ
  have hf := fun y => (hu.nonneg y)
  have hf_rpow : ∀ y, 0 ≤ (u y) ^ p.γ := fun y => Real.rpow_nonneg (hf y) p.γ
  have hu_bdd := hu.cunif_bdd
  have hu_rpow := rpow_cunif_bdd_of_nonneg p hu_bdd hf
  have hVx := Psi_derivative_formula_general (l := 1) (mu := 1) one_pos one_pos hu_rpow x
  have hu_rpow_le_exp : ∀ y, (u y) ^ p.γ ≤ Real.exp (-(p.γ * κ) * y) := by
    intro y
    calc (u y) ^ p.γ ≤ (Real.exp (-κ * y)) ^ p.γ :=
          Real.rpow_le_rpow (hf y) (hu.le_exp y) (by linarith)
      _ = Real.exp (-(p.γ * κ) * y) := by rw [← Real.exp_mul]; congr 1; ring
  have hgk : p.γ * κ < 1 := hγκ
  have h1mgk : 0 < 1 - p.γ * κ := by linarith
  have h1pgk : 0 < 1 + p.γ * κ := by positivity
  have hmk_pos : 0 ≤ p.m * κ := mul_nonneg (by linarith [p.hm]) hκ.le
  have hmk1 : 0 < κ * p.m + 1 := by linarith [mul_pos hκ (by linarith [p.hm] : 0 < p.m)]
  -- Write V'(x) from Psi_derivative_formula_general (with √1=1, μ=1):
  -- V'(x) = -(1/2)·exp(-x)·L(x) + (1/2)·exp(x)·R(x)
  -- V(x) = (1/2)·[exp(-x)·L(x) + exp(x)·R(x)]  (kernel splitting)
  -- -κm·V' + V = (1/2)(κm+1)·exp(-x)·L + (1/2)(1-κm)·exp(x)·R
  -- Use L ≤ exp((1-γκ)x)/(1-γκ), R ≤ exp(-(1+γκ)x)/(1+γκ)
  -- Second term ≤ 0 when mκ ≥ 1, and contributes positively when mκ < 1.
  -- In both cases: total ≤ (1+mγκ²)/(1-γ²κ²) · exp(-γκx).
  set L := ∫ y in Set.Iic x, Real.exp (1 * y) * (u y) ^ p.γ
  set R := ∫ y in Set.Ioi x, Real.exp (-1 * y) * (u y) ^ p.γ
  have hL_int : IntegrableOn (fun y => Real.exp (1 * y) * (u y) ^ p.γ)
      (Set.Iic x) := by
    have hdom : IntegrableOn
        (fun y => Real.exp ((1 - p.γ * κ) * y)) (Set.Iic x) :=
      integrableOn_exp_mul_Iic h1mgk x
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hu_rpow.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hf y) p.γ))]
      calc Real.exp (1 * y) * (u y) ^ p.γ
          ≤ Real.exp (1 * y) * Real.exp (-(p.γ * κ) * y) :=
            mul_le_mul_of_nonneg_left (hu_rpow_le_exp y) (Real.exp_nonneg _)
        _ = Real.exp ((1 - p.γ * κ) * y) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hR_int : IntegrableOn (fun y => Real.exp (-1 * y) * (u y) ^ p.γ)
      (Set.Ioi x) := by
    have hdom : IntegrableOn
        (fun y => Real.exp (-(1 + p.γ * κ) * y)) (Set.Ioi x) :=
      integrableOn_exp_mul_Ioi (by linarith : -(1 + p.γ * κ) < (0 : ℝ)) x
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hu_rpow.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      rw [abs_of_nonneg
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hf y) p.γ))]
      calc Real.exp (-1 * y) * (u y) ^ p.γ
          ≤ Real.exp (-1 * y) * Real.exp (-(p.γ * κ) * y) :=
            mul_le_mul_of_nonneg_left (hu_rpow_le_exp y) (Real.exp_nonneg _)
        _ = Real.exp (-(1 + p.γ * κ) * y) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hL_bound := setIntegral_Iic_exp_le_of_rpow_le hκ hγ_pos hγκ
    hu_rpow_le_exp x hL_int
  have hR_bound := setIntegral_Ioi_exp_le_of_rpow_le hκ hγ_pos hγκ
    hu_rpow_le_exp x hR_int
  -- V'(x) from Psi_derivative_formula_general:
  -- V'(x) = -(1/2)·exp(-x)·L + (1/2)·exp(x)·R
  simp only [Real.sqrt_one] at hVx
  have hV' : deriv (frozenElliptic p u) x =
      -(1 / 2) * Real.exp (-1 * x) * L + (1 / 2) * Real.exp (1 * x) * R := by
    have : (fun z => frozenElliptic p u z) =
        (fun z => Psi (fun y => (u y) ^ p.γ) 1 1 z) := rfl
    rw [show deriv (frozenElliptic p u) x =
        deriv (fun z => Psi (fun y => (u y) ^ p.γ) 1 1 z) x from
      congr_arg (fun f => deriv f x) this, hVx]
  -- V(x) = (1/2)·(exp(-x)·L + exp(x)·R) from kernel splitting
  have hV : frozenElliptic p u x =
      1 / 2 * (Real.exp (-1 * x) * L + Real.exp (1 * x) * R) := by
    exact Psi_kernel_splitting hu_rpow (fun y => hf_rpow y) x
  -- Combine: -κm·V' + V = (1/2)(κm+1)·exp(-x)·L + (1/2)(1-κm)·exp(x)·R
  have hcomb :
      -κ * p.m * deriv (frozenElliptic p u) x + frozenElliptic p u x =
        1 / 2 * (κ * p.m + 1) * (Real.exp (-1 * x) * L) +
          1 / 2 * (1 - κ * p.m) * (Real.exp (1 * x) * R) := by
    rw [hV', hV]; ring
  rw [hcomb]
  -- Apply bounds and coefficient algebra
  have hcoeff :
      (κ * p.m + 1) * (1 + p.γ * κ) + (1 - κ * p.m) * (1 - p.γ * κ) =
        2 * (1 + p.m * p.γ * κ ^ 2) := by ring
  have hden : (1 - p.γ * κ) * (1 + p.γ * κ) = 1 - p.γ ^ 2 * κ ^ 2 := by ring
  have hden_pos : 0 < 1 - p.γ ^ 2 * κ ^ 2 := by nlinarith [sq_nonneg (p.γ * κ - 1)]
  have hexp_combine_L :
      Real.exp (-1 * x) * (Real.exp ((1 - p.γ * κ) * x) / (1 - p.γ * κ)) =
        Real.exp (-(p.γ * κ) * x) / (1 - p.γ * κ) := by
    field_simp [ne_of_gt h1mgk]
    rw [← Real.exp_add]; congr 1; ring
  have hexp_combine_R :
      Real.exp (1 * x) * (Real.exp (-(1 + p.γ * κ) * x) / (1 + p.γ * κ)) =
        Real.exp (-(p.γ * κ) * x) / (1 + p.γ * κ) := by
    field_simp [ne_of_gt h1pgk]
    rw [← Real.exp_add]; congr 1; ring
  -- The LHS after rewriting equals:
  -- (1/2)(κm+1)·exp(-x)·L + (1/2)(1-κm)·exp(x)·R
  -- Bound L and R, simplify exp products, combine coefficients.
  have hL_nonneg : 0 ≤ L := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Iic
    intro y _; exact mul_nonneg (Real.exp_nonneg _) (hf_rpow y)
  have hR_nonneg : 0 ≤ R := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro y _; exact mul_nonneg (Real.exp_nonneg _) (hf_rpow y)
  have hexp_nonneg : 0 ≤ Real.exp (-(p.γ * κ) * x) := Real.exp_nonneg _
  -- First term bound
  have hterm1 :
      1 / 2 * (κ * p.m + 1) * (Real.exp (-1 * x) * L) ≤
        1 / 2 * (κ * p.m + 1) / (1 - p.γ * κ) * Real.exp (-(p.γ * κ) * x) := by
    have h1 : 0 ≤ 1 / 2 * (κ * p.m + 1) := by positivity
    calc 1 / 2 * (κ * p.m + 1) * (Real.exp (-1 * x) * L)
        ≤ 1 / 2 * (κ * p.m + 1) *
            (Real.exp (-1 * x) * (Real.exp ((1 - p.γ * κ) * x) / (1 - p.γ * κ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hL_bound (Real.exp_nonneg _)) h1
      _ = 1 / 2 * (κ * p.m + 1) *
            (Real.exp (-(p.γ * κ) * x) / (1 - p.γ * κ)) := by
          rw [hexp_combine_L]
      _ = _ := by ring
  -- Second term bound
  have hterm2_bound :
      Real.exp (1 * x) * R ≤ Real.exp (-(p.γ * κ) * x) / (1 + p.γ * κ) := by
    calc Real.exp (1 * x) * R
        ≤ Real.exp (1 * x) * (Real.exp (-(1 + p.γ * κ) * x) / (1 + p.γ * κ)) :=
          mul_le_mul_of_nonneg_left hR_bound (Real.exp_nonneg _)
      _ = _ := hexp_combine_R
  -- Both terms contribute positively (using hmκ : κ * p.m ≤ 1)
  have h2 : (0 : ℝ) ≤ 1 / 2 * (1 - κ * p.m) := by linarith
  have hterm2 :
      1 / 2 * (1 - κ * p.m) * (Real.exp (1 * x) * R) ≤
        1 / 2 * (1 - κ * p.m) / (1 + p.γ * κ) *
          Real.exp (-(p.γ * κ) * x) := by
    calc 1 / 2 * (1 - κ * p.m) * (Real.exp (1 * x) * R)
        ≤ 1 / 2 * (1 - κ * p.m) *
            (Real.exp (-(p.γ * κ) * x) / (1 + p.γ * κ)) :=
          mul_le_mul_of_nonneg_left hterm2_bound h2
      _ = _ := by ring
  have htotal := add_le_add hterm1 hterm2
  -- Show the bound sum = target
  suffices hbound_eq :
      1 / 2 * (κ * p.m + 1) / (1 - p.γ * κ) * Real.exp (-(p.γ * κ) * x) +
        1 / 2 * (1 - κ * p.m) / (1 + p.γ * κ) * Real.exp (-(p.γ * κ) * x) =
        (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2) *
          Real.exp (-(p.γ * κ) * x) by
    linarith
  -- Factor out exp(-γκx), use coefficient identity
  have hfact : ∀ a b : ℝ,
      a * Real.exp (-(p.γ * κ) * x) + b * Real.exp (-(p.γ * κ) * x) =
        (a + b) * Real.exp (-(p.γ * κ) * x) := by intros; ring
  rw [hfact]
  congr 1
  rw [← hden]
  rw [div_add_div _ _ (ne_of_gt h1mgk) (ne_of_gt h1pgk)]
  congr 1
  nlinarith [hcoeff]
theorem paperWaveOperator_exp_region_hdom_of_resolvent_bound
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hχ : p.χ ≤ 0) (hM : 1 ≤ M) (hu : InWaveTrapSet κ M u) (x : ℝ)
    (hgap :
      -p.χ * (expDecay κ x) ^ p.m *
          (((1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)) *
            (expDecay κ x) ^ p.γ - (expDecay κ x) ^ p.γ) ≤
        expDecay κ x * (expDecay κ x) ^ p.α) :
    - p.χ * p.m * (expDecay κ x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * (-κ * expDecay κ x)
        + expDecay κ x *
          (-p.χ * (expDecay κ x) ^ (p.m - 1) *
            frozenElliptic p u x
          + p.χ * (expDecay κ x) ^ (p.m + p.γ - 1)) ≤
        expDecay κ x * (expDecay κ x) ^ p.α := by
  let E := expDecay κ x
  let V := frozenElliptic p u x
  let Vx := deriv (frozenElliptic p u) x
  let C := (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)
  have hE_pos : 0 < E := by
    dsimp [E]
    exact expDecay_pos κ x
  have hE_nonneg : 0 ≤ E := hE_pos.le
  have hEgamma :
      Real.exp (-(p.γ * κ) * x) = E ^ p.γ := by
    dsimp [E]
    rw [expDecay_rpow_eq κ p.γ x]
    unfold expDecay
    congr 1
    ring
  have hres :
      -(κ * p.m) * Vx + V ≤ C * E ^ p.γ := by
    dsimp [V, Vx, C]
    have h := chemotaxis_resolvent_bound p hκ hγκ hmκ hM hu x
    rw [hEgamma] at h
    convert h using 1; ring
  have hbracket :
      -(κ * p.m) * Vx + V - E ^ p.γ ≤ C * E ^ p.γ - E ^ p.γ := by
    linarith
  have hcoef_nonneg : 0 ≤ -p.χ * E ^ p.m := by
    exact mul_nonneg (neg_nonneg.mpr hχ)
      (Real.rpow_nonneg hE_nonneg p.m)
  have hchem_le :
      -p.χ * E ^ p.m * (-(κ * p.m) * Vx + V - E ^ p.γ) ≤
        -p.χ * E ^ p.m * (C * E ^ p.γ - E ^ p.γ) :=
    mul_le_mul_of_nonneg_left hbracket hcoef_nonneg
  have hpow_m : E ^ (p.m - 1) * E = E ^ p.m := by
    calc
      E ^ (p.m - 1) * E = E ^ (p.m - 1) * E ^ (1 : ℝ) := by
        rw [Real.rpow_one E]
      _ = E ^ ((p.m - 1) + 1) := by
        rw [Real.rpow_add hE_pos]
      _ = E ^ p.m := by
        congr 1
        ring
  have hpow_mγ : E * E ^ (p.m + p.γ - 1) = E ^ p.m * E ^ p.γ := by
    calc
      E * E ^ (p.m + p.γ - 1) =
          E ^ (1 : ℝ) * E ^ (p.m + p.γ - 1) := by
        rw [Real.rpow_one E]
      _ = E ^ (1 + (p.m + p.γ - 1)) := by
        rw [Real.rpow_add hE_pos]
      _ = E ^ (p.m + p.γ) := by
        congr 1
        ring
      _ = E ^ p.m * E ^ p.γ := by
        rw [← Real.rpow_add hE_pos]
  have hrewrite :
      - p.χ * p.m * E ^ (p.m - 1) * Vx * (-κ * E)
        + E * (-p.χ * E ^ (p.m - 1) * V + p.χ * E ^ (p.m + p.γ - 1)) =
      -p.χ * E ^ p.m * (-(κ * p.m) * Vx + V - E ^ p.γ) := by
    calc
      - p.χ * p.m * E ^ (p.m - 1) * Vx * (-κ * E)
          + E * (-p.χ * E ^ (p.m - 1) * V + p.χ * E ^ (p.m + p.γ - 1))
          =
        - p.χ * p.m * (E ^ (p.m - 1) * E) * Vx * (-κ)
          + (-p.χ * (E ^ (p.m - 1) * E) * V
            + p.χ * (E * E ^ (p.m + p.γ - 1))) := by
            ring
      _ = -p.χ * p.m * E ^ p.m * Vx * (-κ)
          + (-p.χ * E ^ p.m * V + p.χ * (E ^ p.m * E ^ p.γ)) := by
            rw [hpow_m, hpow_mγ]
      _ = -p.χ * E ^ p.m * (-(κ * p.m) * Vx + V - E ^ p.γ) := by
            ring
  dsimp [E, V, Vx, C] at hrewrite hchem_le hgap
  rw [hrewrite]
  exact le_trans hchem_le hgap
theorem paperWaveOperator_exp_nonpos_of_chi_nonpos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hM : 1 ≤ M)
    (hMbound : |p.χ| * (1 + p.m * p.γ * κ ^ 2) /
        (1 - p.γ ^ 2 * κ ^ 2) *
        M ^ (p.m + p.γ - p.α - 1) ≤
        1 + |p.χ| * M ^ (p.m + p.γ - p.α - 1))
    (hu : InWaveTrapSet κ M u)
    {x : ℝ} (hx : Real.exp (-κ * x) < M)
    (hc : c = κ + κ⁻¹) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  apply paperWaveOperator_upperBarrier_exp_region_nonpos_of_dominance p
    (ne_of_gt hκ) hc hx
  -- Use the bridge theorem
  apply paperWaveOperator_exp_region_hdom_of_resolvent_bound p hκ hγκ hmκ hχ hM hu x
  -- hgap: paper equation (4.6)
  -- Goal: -χ · E^m · ((C-1)·E^γ) ≤ E · E^α
  -- i.e., |χ|·(C-1)·E^{m+γ} ≤ E^{α+1}
  set E := expDecay κ x
  set C := (1 + p.m * p.γ * κ ^ 2) / (1 - p.γ ^ 2 * κ ^ 2)
  set δ := p.m + p.γ - p.α - 1
  have hE_pos : 0 < E := expDecay_pos κ x
  have hE_lt_M : E < M := by simpa [E, expDecay] using hx
  have hα_le : p.α ≤ p.m + p.γ - 1 := hα
  -- Factor E^{m+γ} = E^{α+1} · E^{m+γ-α-1}
  have hexp_split :
      E ^ p.m * E ^ p.γ = E ^ (p.α + 1) * E ^ (p.m + p.γ - p.α - 1) := by
    rw [← Real.rpow_add hE_pos, ← Real.rpow_add hE_pos]
    congr 1; ring
  -- E^{m+γ-α-1} ≤ M^{m+γ-α-1} since E < M and exponent ≥ 0
  have hexp_le : 0 ≤ p.m + p.γ - p.α - 1 := by linarith
  have hE_rpow_le :
      E ^ (p.m + p.γ - p.α - 1) ≤ M ^ (p.m + p.γ - p.α - 1) :=
    Real.rpow_le_rpow hE_pos.le hE_lt_M.le hexp_le
  -- E · E^α = E^{α+1}
  have hE_pow :
      E * E ^ p.α = E ^ (p.α + 1) := by
    have : E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
    nth_rw 1 [this]
    rw [← Real.rpow_add hE_pos]; congr 1; ring
  have hγ_pos : 0 < p.γ := by linarith [p.hγ]
  have hγκ_pos : 0 < p.γ * κ := mul_pos hγ_pos hκ
  have hden_pos : 0 < 1 - p.γ ^ 2 * κ ^ 2 := by
    have hsq : (p.γ * κ) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]
      rw [abs_of_pos hγκ_pos]
      exact hγκ
    nlinarith
  have hC_ge_one : 1 ≤ C := by
    dsimp [C]
    rw [le_div_iff₀ hden_pos]
    have hm_nonneg : 0 ≤ p.m := by linarith [p.hm]
    have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
    have hk2_nonneg : 0 ≤ κ ^ 2 := sq_nonneg κ
    have hterm1 : 0 ≤ p.m * p.γ * κ ^ 2 :=
      mul_nonneg (mul_nonneg hm_nonneg hγ_nonneg) hk2_nonneg
    have hterm2 : 0 ≤ p.γ ^ 2 * κ ^ 2 :=
      mul_nonneg (sq_nonneg p.γ) hk2_nonneg
    nlinarith
  have hcoef_nonneg : 0 ≤ |p.χ| * (C - 1) := by
    exact mul_nonneg (abs_nonneg p.χ) (sub_nonneg.mpr hC_ge_one)
  have hMboundC :
      |p.χ| * C * M ^ δ ≤ 1 + |p.χ| * M ^ δ := by
    have heq :
        |p.χ| * C * M ^ δ =
          |p.χ| * (1 + p.m * p.γ * κ ^ 2) /
            (1 - p.γ ^ 2 * κ ^ 2) * M ^ δ := by
      dsimp [C]
      ring
    rw [heq]
    exact hMbound
  have hcoef_M : |p.χ| * (C - 1) * M ^ δ ≤ 1 := by
    nlinarith
  have hE_rpow_le_delta : E ^ δ ≤ M ^ δ := by
    simpa [δ] using hE_rpow_le
  have hcoef_E : |p.χ| * (C - 1) * E ^ δ ≤ 1 := by
    exact le_trans
      (mul_le_mul_of_nonneg_left hE_rpow_le_delta hcoef_nonneg) hcoef_M
  have hminus_chi : -p.χ = |p.χ| := by
    rw [abs_of_nonpos hχ]
  have hright_nonneg : 0 ≤ E * E ^ p.α := by
    exact mul_nonneg hE_pos.le (Real.rpow_nonneg hE_pos.le p.α)
  calc
    -p.χ * E ^ p.m * (C * E ^ p.γ - E ^ p.γ)
        = (|p.χ| * (C - 1) * E ^ δ) * (E * E ^ p.α) := by
          rw [hminus_chi, hE_pow]
          calc
            |p.χ| * E ^ p.m * (C * E ^ p.γ - E ^ p.γ)
                = |p.χ| * (C - 1) * (E ^ p.m * E ^ p.γ) := by ring
            _ = |p.χ| * (C - 1) *
                  (E ^ (p.α + 1) * E ^ (p.m + p.γ - p.α - 1)) := by
                rw [hexp_split]
            _ = |p.χ| * (C - 1) * (E ^ (p.α + 1) * E ^ δ) := by
                simp [δ]
            _ = (|p.χ| * (C - 1) * E ^ δ) * E ^ (p.α + 1) := by ring
    _ ≤ 1 * (E * E ^ p.α) :=
        mul_le_mul_of_nonneg_right hcoef_E hright_nonneg
    _ = E * E ^ p.α := by ring
theorem Lemma_4_1_neg_holds_away_from_interface
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hγκ : p.γ * κ < 1) (hmκ : κ * p.m ≤ 1)
    (hM : 1 ≤ M)
    (hMbound : |p.χ| * (1 + p.m * p.γ * κ ^ 2) /
        (1 - p.γ ^ 2 * κ ^ 2) *
        M ^ (p.m + p.γ - p.α - 1) ≤
        1 + |p.χ| * M ^ (p.m + p.γ - p.α - 1))
    (hu : InWaveTrapSet κ M u)
    (hc : c = κ + κ⁻¹) :
    ∀ x, Real.exp (-κ * x) ≠ M →
      paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  intro x hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact paperWaveOperator_exp_nonpos_of_chi_nonpos p hχ hα hκ hκ1 hγκ hmκ
      hM hMbound hu hlt hc
  · exact paperWaveOperator_upperBarrier_const_region_nonpos_neg p hχ hα hκ hM hu hgt
def Lemma_4_2 : Prop :=
  ∀ p : CMParams, ∀ κ κtilde M c : ℝ,
    0 < κ → κ < 1 →
      κ < κtilde →
      κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1) →
      1 ≤ M → c = κ + κ⁻¹ →
        ∀ D : ℝ,
          subsolutionDThreshold p.χ M κ κtilde p.m p.γ c < D →
            ∀ u : ℝ → ℝ, InWaveTrapSet κ M u →
              IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
                (Set.Ioi (lowerBarrierXMinus κ κtilde D)) ∧
              ∀ d : ℝ, 0 < d → d ≤ constantSubsolutionThreshold p.χ κ κtilde D →
                IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ
/-- The finite-time upper barrier from Paper1 Remark 4.2:
`\tilde U^+_{κ,M}(x) = min {M, M exp(-κx)}`. -/
def scaledUpperBarrier (κ M : ℝ) : ℝ → ℝ :=
  fun x => min M (M * Real.exp (-κ * x))
/-- The finite-time trapping set `\tilde E_{κ,M,T}` from Paper1 Remark 4.2. -/
def InTimeWaveTrapSet
    (κ M T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
    IsCUnifBdd (u t) ∧
      ∀ x : ℝ, 0 ≤ u t x ∧ u t x ≤ scaledUpperBarrier κ M x
def MChi (p : CMParams) : ℝ :=
  if p.χ ≤ 0 then 1 else (1 / (1 - p.χ)) ^ (1 / p.α)
theorem MChi_eq_one_of_chi_nonpos (p : CMParams) (hχ : p.χ ≤ 0) :
    MChi p = 1 := by
  simp [MChi, hχ]
theorem MChi_eq_rpow_of_chi_pos (p : CMParams) (hχ : 0 < p.χ) :
    MChi p = (1 / (1 - p.χ)) ^ (1 / p.α) := by
  simp [MChi, not_le.mpr hχ]
theorem MChi_eq_rpow_of_chi_nonneg_lt_one
    (p : CMParams) (hχ_nonneg : 0 ≤ p.χ) (_hχ_lt : p.χ < 1) :
    MChi p = (1 / (1 - p.χ)) ^ (1 / p.α) := by
  by_cases hχ_zero : p.χ = 0
  · have hχ_nonpos : p.χ ≤ 0 := by linarith
    simp [MChi_eq_one_of_chi_nonpos p hχ_nonpos, hχ_zero]
  · exact
      MChi_eq_rpow_of_chi_pos p
        (lt_of_le_of_ne hχ_nonneg (Ne.symm hχ_zero))
theorem MChi_pos_of_chi_lt_one (p : CMParams) (hχ : p.χ < 1) :
    0 < MChi p := by
  by_cases hχ_nonpos : p.χ ≤ 0
  · simp [MChi, hχ_nonpos]
  · have hχ_pos : 0 < p.χ := lt_of_not_ge hχ_nonpos
    have hden_pos : 0 < 1 - p.χ := by linarith
    rw [MChi_eq_rpow_of_chi_pos p hχ_pos]
    exact Real.rpow_pos_of_pos (div_pos one_pos hden_pos) _
theorem one_le_MChi_of_chi_nonneg_lt_one
    (p : CMParams) (hχ_nonneg : 0 ≤ p.χ) (hχ_lt : p.χ < 1) :
    1 ≤ MChi p := by
  by_cases hχ_zero : p.χ = 0
  · have hχ_nonpos : p.χ ≤ 0 := by linarith
    simp [MChi_eq_one_of_chi_nonpos p hχ_nonpos]
  · have hχ_pos : 0 < p.χ := lt_of_le_of_ne hχ_nonneg (Ne.symm hχ_zero)
    have hden_pos : 0 < 1 - p.χ := by linarith
    have hbase : 1 ≤ 1 / (1 - p.χ) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hα_pos : 0 < p.α := lt_of_lt_of_le one_pos p.hα
    have hexp_nonneg : 0 ≤ 1 / p.α := by positivity
    rw [MChi_eq_rpow_of_chi_pos p hχ_pos]
    exact Real.one_le_rpow hbase hexp_nonneg
theorem MChi_nonneg_of_chi_lt_one (p : CMParams) (hχ : p.χ < 1) :
    0 ≤ MChi p :=
  (MChi_pos_of_chi_lt_one p hχ).le
def HasWaveUpperTailBound (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧ U x ≤ min (MChi p) (Real.exp (-(kappa c) * x))
def HasStrictWaveUpperTailBound (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧ U x < min (MChi p) (Real.exp (-(kappa c) * x))
theorem HasWaveUpperTailBound.pos {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (x : ℝ) :
    0 < U x :=
  (h x).1
theorem HasWaveUpperTailBound.le_MChi {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (x : ℝ) :
    U x ≤ MChi p :=
  le_trans (h x).2 (min_le_left _ _)
def WaveDerivativeTendsZero (U : ℝ → ℝ) : Prop :=
  Tendsto (fun x => deriv U x) atBot (𝓝 0) ∧
    Tendsto (fun x => deriv U x) atTop (𝓝 0)
theorem gamma_mul_kappa_lt_one_of_gamma_add_inv_lt_speed
    {c gamma : ℝ} (hc : 2 < c) (hgamma : 1 ≤ gamma)
    (hspeed : gamma + gamma⁻¹ < c) :
    gamma * kappa c < 1 := by
  by_contra hnot
  push Not at hnot
  have hk_pos : 0 < kappa c := kappa_pos_of_two_lt hc
  have hk_lt_one : kappa c < 1 := kappa_lt_one_of_two_lt hc
  have hgamma_pos : 0 < gamma := lt_of_lt_of_le zero_lt_one hgamma
  have hgamma_ne : gamma ≠ 0 := ne_of_gt hgamma_pos
  have hk_ne : kappa c ≠ 0 := ne_of_gt hk_pos
  have hgamma_ge_k : kappa c ≤ gamma :=
    le_trans hk_lt_one.le hgamma
  have hdiff :
      gamma * kappa c * (gamma + gamma⁻¹) -
          gamma * kappa c * (kappa c + (kappa c)⁻¹) =
        (gamma - kappa c) * (gamma * kappa c - 1) := by
    field_simp [hgamma_ne, hk_ne]
    ring
  have hnonneg :
      0 ≤ gamma * kappa c * (gamma + gamma⁻¹) -
        gamma * kappa c * (kappa c + (kappa c)⁻¹) := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hgamma_ge_k)
      (sub_nonneg.mpr hnot)
  have hsum_le : kappa c + (kappa c)⁻¹ ≤ gamma + gamma⁻¹ := by
    have hmul :
        gamma * kappa c * (kappa c + (kappa c)⁻¹) ≤
          gamma * kappa c * (gamma + gamma⁻¹) := by
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos hgamma_pos hk_pos)
  have hc_eq : kappa c + (kappa c)⁻¹ = c :=
    kappa_add_inv_eq_of_two_lt hc
  linarith
/-- The explicit log-derivative bound from Paper1 Lemma 5.2. -/
def logDerivativeBoundFormula (p : CMParams) (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) +
      Real.sqrt
        ((c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1)) ^ 2 +
          4 * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
          4 * (MChi p) ^ p.α))
/-- The constant `M'_{\chi,m,\alpha,\gamma}` from Paper1 Remark 5.1. -/
def remark51MPrime (p : CMParams) : ℝ :=
  |p.χ| * (MChi p) ^ (p.m + p.γ) + (MChi p) ^ (1 + p.α)
/-- The quantity `|χ|^σ` used throughout Paper1 Remarks 5.1--5.2.

This is a real power.  In particular, it is not the product `|χ| * σ`.
The distinction is essential in Section 5, where the paper later sets
`σ = 1/6`. -/
noncomputable def remark5ChiSigma (p : CMParams) (sigma : ℝ) : ℝ :=
  |p.χ| ^ sigma
theorem remark5ChiSigma_nonneg (p : CMParams) (sigma : ℝ) :
    0 ≤ remark5ChiSigma p sigma := by
  exact Real.rpow_nonneg (abs_nonneg p.χ) sigma
/-- The stronger speed hypothesis used in Paper1 Remarks 5.1 and 5.2. -/
def remark5SpeedCondition (p : CMParams) (c sigma : ℝ) : Prop :=
  c >
    max
      (p.γ + remark5ChiSigma p sigma + 1 / (p.γ + remark5ChiSigma p sigma))
      (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
        remark5ChiSigma p sigma)
/-- Regularity hypotheses for traveling waves needed by Remark 5.1.
These follow from ODE bootstrap and Lemma 5.1 signal estimates,
but are not part of the bare `IsTravelingWave` structure. -/
structure TravelingWaveRegularity
    (p : CMParams) (c : ℝ) (U V : ℝ → ℝ) : Prop where
  U_diff : ∀ x, DifferentiableAt ℝ U x
  U_cont : Continuous U
  V_diff : ∀ x, DifferentiableAt ℝ V x
  V_deriv_diff : ∀ x, DifferentiableAt ℝ (deriv V) x
  deriv_U_cont : Continuous (deriv U)
  deriv_U_diff : Differentiable ℝ (deriv U)
  deriv_U_tendszero :
    Tendsto (deriv U) atTop (𝓝 0) ∧ Tendsto (deriv U) atBot (𝓝 0)
  V_nn : ∀ x, 0 ≤ V x
  V_bound : ∀ x, |V x| ≤ (MChi p) ^ p.γ ∧
      |deriv V x| ≤ (MChi p) ^ p.γ
theorem remark51MPrime_nonneg_of_MChi_pos
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ remark51MPrime p := by
  unfold remark51MPrime
  exact add_nonneg
    (mul_nonneg (abs_nonneg p.χ) (Real.rpow_pos_of_pos hM _).le)
    (Real.rpow_pos_of_pos hM _).le
def Remark52GammaSpeedAlgebra : Prop :=
  ∀ p : CMParams, ∀ c sigma : ℝ,
    0 < sigma → p.χ ≠ 0 → remark5SpeedCondition p c sigma →
      p.γ + p.γ⁻¹ < c
def Lemma_5_3 : Prop :=
  ∀ gamma M eta : ℝ,
    1 ≤ gamma → 1 ≤ M → 0 < eta → eta < 1 →
      ∀ u1 u2 : ℝ → ℝ,
        IsCUnifBdd u1 → IsCUnifBdd u2 →
        (∀ x, 0 ≤ u1 x ∧ u1 x ≤ M) →
        (∀ x, 0 ≤ u2 x ∧ u2 x ≤ M) →
        Integrable
          (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) →
          let v := Psi (fun x => u2 x ^ gamma - u1 x ^ gamma) 1 1
          let U := fun x => Real.exp (eta * x) * (u2 x - u1 x)
          let V := fun x => Real.exp (eta * x) * v x
          (∫ x : ℝ, |V x| ^ 2 ≤
              gamma ^ 2 * M ^ (2 * (gamma - 1)) / (1 - eta) ^ 2 *
                ∫ x : ℝ, |U x| ^ 2) ∧
            (∫ x : ℝ, |deriv V x| ^ 2 ≤
              gamma ^ 2 * M ^ (2 * (gamma - 1)) / (1 - eta ^ 2) *
                ∫ x : ℝ, |U x| ^ 2)
/-- Paper1 Proposition 1.1: global existence and boundedness of Cauchy solutions. -/
def Proposition_1_1 : Prop :=
  (∀ p : CMParams, p.χ ≤ 0 →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalNonnegativeCauchySolutionFrom p u₀ u v ∧
        (∀ M, (∀ x, u₀ x ≤ M) →
          ∀ t x, 0 ≤ t → u t x ≤ max 1 M) ∧
        UniformLimsupLe u 1) ∧
  (∀ p : CMParams,
    (0 < p.χ ∧ p.α > p.m + p.γ - 1) ∨
      (0 < p.χ ∧
        p.χ < min
          ((p.m + p.γ - 1) / (2 * p.m - 1))
          ((p.m + p.γ - 1) / (p.γ - 1)) ∧
        p.α = p.m + p.γ - 1) →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalNonnegativeCauchySolutionFrom p u₀ u v ∧
        UniformEventuallyBounded u ∧
        (0 < p.χ → p.χ < 1 → UniformLimsupLe u ((1 / (1 - p.χ)) ^ (1 / p.α))))
/-- Paper1 Proposition 1.2: stability of the positive constant solution. -/
def Proposition_1_2 : Prop :=
  (∀ p : CMParams, p.χ ≤ 0 →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ → UniformlyPositive u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalCauchySolutionFrom p u₀ u v ∧
        UniformConvergesToConstant u 1) ∧
  (∀ p : CMParams, 0 < p.χ → p.χ < (1 / 2 : ℝ) →
    p.m + p.γ - 1 ≤ p.α →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ → UniformlyPositive u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalCauchySolutionFrom p u₀ u v ∧
        UniformConvergesToConstant u 1)
/-- Paper1 Theorem 1.1: existence of traveling waves. -/
def Theorem_1_1 : Prop :=
  (∀ p : CMParams, p.α ≤ p.m + p.γ - 1 → p.χ ≤ 0 →
    ∀ c : ℝ, cStarLower p < c →
      ∃ U V : ℝ → ℝ,
        IsMonotoneTravelingWave p c U V ∧
        ShenUpperBoundNegative c U ∧
        ∀ κ₁, kappa c < κ₁ →
          κ₁ < min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1) →
          HasWaveRightTailAsymptotic c κ₁ U) ∧
  (∀ p : CMParams, p.α = p.m + p.γ - 1 →
    0 ≤ p.χ → p.χ < min (1 / 2 : ℝ) (chiStar p) →
    ∀ c : ℝ, 2 < c →
      ∃ U V : ℝ → ℝ,
        IsTravelingWave p c U V ∧
        ShenUpperBoundPositive p c U ∧
        ∀ κ₁, kappa c < κ₁ →
          κ₁ < min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1) →
          HasWaveRightTailAsymptotic c κ₁ U)
def StableWaveParameterRegime (p : CMParams) : Prop :=
  (p.χ < 0 ∧ p.α ≤ p.m + p.γ - 1) ∨
    (0 ≤ p.χ ∧ p.χ < chiStar p ∧ p.α = p.m + p.γ - 1)
def stabilitySpeedBaseline (p : CMParams) : ℝ :=
  1 + |p.χ| ^ (1 / 6 : ℝ) + (1 + |p.χ| ^ (1 / 6 : ℝ))⁻¹
/-- The paper's `c**_{χ,m,α,γ} - γ - γ⁻¹ = O(|χ|^{1/6})`
as `χ → 0`, represented by an explicit big-O bound for a threshold family. -/
def StabilitySpeedThresholdFamilyAsymptotic
    (p : CMParams) (cStarStar : ℝ → ℝ) : Prop :=
  ∃ A > 0, ∃ δ > 0, ∀ χ : ℝ, |χ| < δ →
    |cStarStar χ - (p.γ + p.γ⁻¹)| ≤ A * |χ| ^ (1 / 6 : ℝ)
theorem StableWaveParameterRegime.chi_lt_one
    {p : CMParams} (h : StableWaveParameterRegime p) :
    p.χ < 1 := by
  rcases h with h | h
  · linarith [h.1]
  · exact lt_of_lt_of_le h.2.1 (chiStar_le_one p)
theorem StableWaveParameterRegime.MChi_pos
    {p : CMParams} (h : StableWaveParameterRegime p) :
    0 < MChi p :=
  MChi_pos_of_chi_lt_one p h.chi_lt_one
end
end Chemotaxis.Paper1
end


