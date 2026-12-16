-- Prove2me | Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
-- name    : Chemotaxis_Paper1_TravelingWaveEstimatesBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:25.48173+00:00
-- url     : https://prove2.me/theorems/c1a4cd26-a367-5c0d-bb4b-c441f35a9d24
-- title:
--   Frozen-coefficient wave operators, exponential barriers and trapping sets for traveling waves of a chemotaxis system with logistic growth
-- statement:
--   Fix real parameters $m,\alpha,\gamma\ge1$ and $\chi\in\mathbb R$ of the one-dimensional chemotaxis system with logistic growth
--   $$u_t=u_{xx}-\chi\,(u^m v_x)_x+u(1-u^\alpha),\qquad v_{xx}-v+u^\gamma=0,\qquad x\in\mathbb R.$$
--   A global classical solution is a pair $(u,v)$ that is a classical solution on $(0,T)$ for every $T>0$. A traveling wave of speed $c>0$ is a positive profile $U$ with a signal profile $V$ solving $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ on $\mathbb R$ with $(U,V)\to(1,1)$ at $-\infty$ and $(U,V)\to(0,0)$ at $+\infty$. For $c\ge2$ put $\kappa(c)=(c-\sqrt{c^2-4})/2$, the smaller root of $\kappa^2-c\kappa+1=0$, and $\chi^*=\min\{1,(2m+2\gamma)/(m^2+m+2\gamma)\}$. A function on $\mathbb R$ is called bounded continuous if it is continuous and bounded. The elliptic smoothing operator is $\Psi_{l,\mu}[u](x)=\frac{\mu}{2\sqrt l}\int_{\mathbb R}e^{-\sqrt l\,|x-y|}u(y)\,dy$ for $l,\mu>0$.
--
--   Definitions concerning the Cauchy problem. A nonnegative initial datum is a bounded continuous function $u_0\ge0$. A datum in the stronger sense is a bounded uniformly continuous function $u_0\ge0$. A datum is uniformly positive if $u_0\ge\delta$ on $\mathbb R$ for some $\delta>0$, and strictly positive at the left if $u_0\ge\delta$ for all sufficiently negative $x$ for some $\delta>0$. A function $u$ has initial datum $u_0$ if $u(0,\cdot)=u_0$, and it has the uniform initial trace $u_0$ if for every $\varepsilon>0$ there is $\delta>0$ with $|u(t,x)-u_0(x)|<\varepsilon$ for all $x$ and all $t\in[0,\delta)$. A global Cauchy solution from $u_0$ is a global classical solution $(u,v)$ with initial datum $u_0$, the uniform initial trace $u_0$ and $u(t,x)>0$ for all $t>0$ and all $x$. The nonnegative variant requires instead $u(t,x)\ge0$ for all $t\ge0$ and all $x$, so that it admits the zero solution. Further, $u$ is uniformly eventually bounded if there is $M$ with $\sup_x|u(t,x)|\le M$ for all large $t$. It satisfies $\limsup\le L$ uniformly if for every $\varepsilon>0$ one has $u(t,x)\le L+\varepsilon$ for all $x$ and all large $t$. It converges uniformly to a constant $a$ if for every $\varepsilon>0$ there is $T$ with $|u(t,x)-a|<\varepsilon$ for all $x$ and all $t\ge T$. Convergence to a profile $U$ in the moving frame of speed $c$ is uniform if $\sup_x|u(t,x)-U(x-ct)|\to0$ as $t\to\infty$. For $\eta\in\mathbb R$ weighted $L^2$ closeness of $u_0$ and $U$ means integrability of $e^{2\eta x}|u_0-U|^2$, and weighted $L^2$ convergence in the moving frame means $\int e^{2\eta x}|u(t,x)-U(x-ct)|^2dx\to0$ as $t\to\infty$.
--
--   Definitions concerning profiles. A profile $U$ has the right tail asymptotic with exponent $\kappa_1$ if $e^{(\kappa_1-\kappa(c))x}\big(U(x)e^{\kappa(c)x}-1\big)\to0$ as $x\to+\infty$. The first upper bound condition on $U$ is $0<U(x)<\max\{1,e^{-\kappa(c)x}\}$ for all $x$, and the second is $0<U(x)<\min\{(1/(1-\chi))^{1/\alpha},e^{-\kappa(c)x}\}$ for all $x$. An exponential weight is a $C^2$ function $w>0$ on $\mathbb R$ such that for some positive constants $w(x)\le e^{-k|x|}$, $|w'|\le kw$ and $|w''|\le kw$ for all $x$. A stationary frozen profile with speed $c>0$ is a function $U>0$ with $\mathcal F_{c,U}[U]=0$, $V_U''-V_U+U^\gamma=0$, $(U,V_U)\to(1,1)$ at $-\infty$ and $(U,V_U)\to(0,0)$ at $+\infty$, where $\mathcal F$ and $V_U$ are defined below. Convergence of a sequence $f_n$ to $f$ locally uniformly means that for every $R,\varepsilon>0$ one has $|f_n(x)-f(x)|<\varepsilon$ for all $|x|\le R$ and all large $n$. For a map $\mathcal T$ from profiles to profiles and a family of profiles, continuity of $\mathcal T$ in the local-uniform topology on the family means that $f_n\to f$ locally uniformly with all $f_n$ and $f$ in the family implies $\mathcal T f_n\to\mathcal Tf$ locally uniformly. A sequence is locally uniformly asymptotically fixed by $\mathcal T$ if $\mathcal Tf_n-f_n\to0$ locally uniformly. The range of $\mathcal T$ is locally uniformly sequentially compact on the family if every sequence in the family has a subsequence along which $\mathcal Tf_n$ converges locally uniformly to a member of the family.
--
--   The frozen operators. For a bounded continuous nonnegative $u$ put $V_u=\Psi_{1,1}[u^\gamma]=\tfrac12\int e^{-|x-y|}u(y)^\gamma\,dy$. For a function $W$ and speed $c$ the frozen wave operator and the expanded-form wave operator are
--   $$\mathcal F_{c,u}[W]=W''+cW'-\chi\big(W^mV_u'\big)'+W(1-W^\alpha),$$
--   $$\mathcal P_{c,u}[W]=W''+cW'-\chi mW^{m-1}V_u'W'+W\Big(1-\chi W^{m-1}V_u-\big(W^\alpha-\chi W^{m+\gamma-1}\big)\Big).$$
--   A function $W$ is a frozen supersolution if $\mathcal F_{c,u}[W]\le0$ everywhere, a frozen subsolution on a set $S$ if $\mathcal F_{c,u}[W]\ge0$ on $S$, and a expanded-form subsolution on $S$ if $\mathcal P_{c,u}[W]\ge0$ on $S$.
--
--   Barriers. For $\kappa\in\mathbb R$ let $E_\kappa(x)=e^{-\kappa x}$. The upper barrier is $\overline U_{\kappa,M}(x)=\min\{M,e^{-\kappa x}\}$. For $\kappa,\tilde\kappa,D\in\mathbb R$ the raw lower barrier is $\underline U(x)=e^{-\kappa x}-De^{-\tilde\kappa x}$, with the two points $x_-=\ln D/(\tilde\kappa-\kappa)$ and $x_+=\ln(\tilde\kappa D/\kappa)/(\tilde\kappa-\kappa)$, and the plateau lower barrier equals $\underline U(x_+)$ for $x\le x_+$ and $\underline U(x)$ for $x>x_+$. The trapping set $\mathcal E_{\kappa,M}$ consists of the bounded continuous functions $u$ with $0\le u(x)\le\overline U_{\kappa,M}(x)$ for all $x$, and the monotone trapping set consists of those members that are nonincreasing.
--
--   Statements formulated as propositions. Several statements are only formulated here as propositions and are not asserted. For an abstract datum $S$ consisting of norm functionals $\|\cdot\|_{L^p}$, $\|\cdot\|_{L^q}$, $\|\cdot\|_{L^\infty}$, a gradient norm $\|\cdot\|_{G,q}$, a semigroup $S_tu$ and a divergence semigroup $\mathrm{div}_tu$, the first proposition says that for all $1<p\le q$ there are positive constants (not necessarily equal) $C_{pq}$ and $C_p$ such that for all $t>0$ and all $u$ one has $\|S_tu\|_{L^q}\le C_{pq}t^{-\frac12(\frac1p-\frac1q)}e^{-t}\|u\|_{L^p}$, $\|S_tu\|_{G,q}\le C_{pq}t^{-\frac12-\frac12(\frac1p-\frac1q)}e^{-t}\|u\|_{L^p}$ and $\|\mathrm{div}_tu\|_{L^\infty}\le C_pt^{-\frac12-\frac1{2p}}e^{-t}\|u\|_{L^p}$. Two concrete data of this kind are defined. In the first, $\|u\|_{L^p}$ equals $\int|u|$ if $u$ is integrable and $1$ otherwise (for every $p$), $\|u\|_{L^q}=\|u\|_{L^\infty}=|u(0)|$, the gradient norm is identically zero, and for integrable $u$ one has $S_tu=\sqrt{4\pi t}\,e^{-2t}\,(G_t*u)$ and $\mathrm{div}_tu=h(t)^{-1}e^{-2t}\,\partial_x(G_t*u)$, where $G_t(x)=(4\pi t)^{-1/2}e^{-x^2/(4t)}$ is the heat kernel and $h(t)=\frac1{2t}\frac1{\sqrt{4\pi t}}\big(\sqrt{1/(4t)}\big)^{-1}$, both being $0$ for non-integrable $u$. In the second, $u$ is admissible if it is bounded and almost everywhere strongly measurable, $\|u\|_{L^p}$ is a chosen bound of $|u|$ if $u$ is bounded and $1$ otherwise, $\|u\|_{L^q}=\|u\|_{L^\infty}=|u(0)|$, the gradient norm is zero, $S_tu=e^{-2t}\,(G_t*u)$ for admissible $u$, and $\mathrm{div}_tu(x)=\big(2/\sqrt{4\pi t}\big)^{-1}e^{-2t}\int G_t'(x-y)\,u(y)\,dy$ for admissible $u$, and both vanish for non-admissible $u$.
--
--   The second proposition asserts, for all $p>1$ and $\gamma,l,\mu>0$, the existence of $k_{\max}>0$ and $C>0$ such that for every $k\in[0,k_{\max})$, every bounded continuous $u\ge0$ and every exponential weight $w$ with $|w'|\le kw$ and $|w''|\le kw$ for which $u^{\gamma p}w$ is integrable, the function $|(\Psi_{l,\mu}[u^\gamma])'|^pw$ is integrable and
--   $$\int|(\Psi_{l,\mu}[u^\gamma])'|^pw\,dx\le C\int u^{\gamma p}w\,dx.$$
--   The third proposition is the Jensen-type inequality that for nonnegative functions $K$ and $f$ with $K$ integrable, $A=\int K>0$, $p\ge1$, and $Kf$, $Kf^p$ integrable, one has $(\int Kf)^p\le A^{p-1}\int Kf^p$. The fourth proposition says that for bounded continuous $u\ge0$, $l,\mu>0$ and $p\ge1$ one has $\Psi_{l,\mu}[u](x)^p\le\big(\tfrac{\mu}{2\sqrt l}\big)^p\big(\tfrac2{\sqrt l}\big)^{p-1}\int e^{-\sqrt l|x-y|}u(y)^p\,dy$ for all $x$. The fifth is the property of a given function $u$ and given $l,\mu$ that, for every $x$,
--   $$\frac{d}{dx}\Psi_{l,\mu}[u](x)=-\frac\mu2e^{-\sqrt l\,x}\int_{-\infty}^xe^{\sqrt l\,y}u(y)\,dy+\frac\mu2e^{\sqrt l\,x}\int_x^\infty e^{-\sqrt l\,y}u(y)\,dy.$$
--
--   Auxiliary facts, basic analysis. A continuous function on $\mathbb R$ with finite limits at $-\infty$ and $+\infty$, which may differ, is uniformly continuous. Consequently a continuous traveling-wave profile is uniformly continuous. If $l>0$ and $u$ is bounded continuous, then $y\mapsto e^{-\sqrt l|x-y|}u(y)$ is integrable for every $x$. The zero function is bounded and bounded continuous, and a $C^2$ function composed with a translation is $C^2$.
--
--   Auxiliary facts, the frozen elliptic function. Let $u$ be bounded continuous and nonnegative. Then $V_u\ge0$, $V_u$ is continuous and differentiable, $u^\gamma$ is bounded continuous, $V_u''=V_u-u^\gamma$ holds at every point (equivalently $V_u''-V_u+u^\gamma=0$), the derivative $V_u'$ is differentiable, and $|V_u'|\le V_u$. If in addition $u^\gamma\le M$ with $M\ge0$, then $V_u\le M$.
--
--   Auxiliary facts, comparison of the two operators. For constants, $\mathcal P_{c,u}[M]=M\big(1-\chi M^{m-1}V_u-(M^\alpha-\chi M^{m+\gamma-1})\big)$. If $u$ is bounded continuous and nonnegative, $W\ge0$ everywhere, $W$ is differentiable at $x$ and $V_u'$ is differentiable at $x$, then at that $x$
--   $$\mathcal P_{c,u}[W]=\mathcal F_{c,u}[W]+\chi\,W^m\big(W^\gamma-u^\gamma\big).$$
--   In particular, for bounded continuous nonnegative $U$ differentiable at $x$ with $V_U'$ differentiable at $x$, one has $\mathcal P_{c,U}[U](x)=\mathcal F_{c,U}[U](x)$.
--
--   Auxiliary facts, exponential functions. The function $E_\kappa$ is positive, continuous and has derivatives $E_\kappa'=-\kappa E_\kappa$ and $E_\kappa''=\kappa^2E_\kappa$, hence $E_\kappa''+cE_\kappa'+E_\kappa=(\kappa^2-c\kappa+1)E_\kappa$, which vanishes when $\kappa\ne0$ and $c=\kappa+\kappa^{-1}$. For the upper barrier one has $\overline U_{\kappa,M}\le M$ and $\overline U_{\kappa,M}\le e^{-\kappa x}$, it equals $M$ where $M\le e^{-\kappa x}$ and equals $e^{-\kappa x}$ where $e^{-\kappa x}\le M$. It is continuous, nonnegative for $M\ge0$, positive for $M>0$, and nonincreasing for $\kappa\ge0$. On the open set $\{M<e^{-\kappa x}\}$ it is locally constant, so its first and second derivatives vanish, and on $\{e^{-\kappa x}<M\}$ it is locally $E_\kappa$, so its derivatives are $-\kappa E_\kappa$ and $\kappa^2E_\kappa$. At an interface point $x$ with $\kappa>0$ and $e^{-\kappa x}=M$ the left derivative is $0$ and the right derivative is $-\kappa M$, so $\overline U_{\kappa,M}$ is not differentiable at $x$ when $M>0$.
--
--   Auxiliary facts, the lower barriers. The raw lower barrier is continuous with first derivative $-\kappa e^{-\kappa x}+D\tilde\kappa e^{-\tilde\kappa x}$ and second derivative $\kappa^2e^{-\kappa x}-D\tilde\kappa^2e^{-\tilde\kappa x}$. Hence $\underline U''+c\underline U'+\underline U=(\kappa^2-c\kappa+1)e^{-\kappa x}-D(\tilde\kappa^2-c\tilde\kappa+1)e^{-\tilde\kappa x}$, which for $\kappa\ne0$ and $c=\kappa+\kappa^{-1}$ equals $D(c\tilde\kappa-\tilde\kappa^2-1)e^{-\tilde\kappa x}$. If $0<\kappa<1$, $\kappa<\tilde\kappa\le1$ and $c=\kappa+\kappa^{-1}$, then $\tilde\kappa^2-c\tilde\kappa+1=(\tilde\kappa-\kappa)(\tilde\kappa-\kappa^{-1})<0$, so $c\tilde\kappa-\tilde\kappa^2-1>0$. One has $\underline U(x)=e^{-\kappa x}(1-De^{-(\tilde\kappa-\kappa)x})$, and $\underline U\le e^{-\kappa x}$ for $D\ge0$. If $\tilde\kappa>\kappa$ and $D>0$ then $\underline U(x)>0$ for $x>x_-$. If in addition $\kappa>0$ then $x_-<x_+$, $x_-\ge0$ when $D\ge1$, $\underline U'(x)\le0$ for $x\ge x_+$, $\underline U'(x)\ge0$ for $x\le x_+$, and $\underline U(x_+)>0$. For the plateau barrier, if $\kappa>0$, $\tilde\kappa>\kappa$ and $D>0$ it is positive everywhere, and if $\kappa\ge0$, $D\ge0$ it is bounded above by $e^{-\kappa x}$ for every $x$ and by $e^{-\kappa x_+}$ globally.
--
--   Auxiliary facts, trapping sets. Members of $\mathcal E_{\kappa,M}$ are bounded continuous, nonnegative, bounded by $M$ and by $e^{-\kappa x}$, and satisfy $u^a\le M^a$ for $a\ge0$. The zero function belongs to $\mathcal E_{\kappa,M}$ and to the monotone trapping set whenever $M\ge0$. For $u\in\mathcal E_{\kappa,M}$ one has $V_u\ge0$ and, when $M>0$, $V_u\le M^\gamma$.
--
--   Auxiliary facts, the wave operator on barriers. Let $u\in\mathcal E_{\kappa,M}$ with $M\ge1$. If $\kappa>0$, $\chi\le0$ and $\alpha\le m+\gamma-1$ then $\mathcal P_{c,u}[M]\le0$ everywhere. If $0\le\chi<\chi^*$, $\alpha=m+\gamma-1$ and $(1-\chi)^{-1/\alpha}\le M$ then also $\mathcal P_{c,u}[M]\le0$ everywhere, which uses that $\chi<1$ and $M\ge(1-\chi)^{-1/\alpha}$ imply $(1-\chi)M^\alpha\ge1$. At every $x$ with $M<e^{-\kappa x}$ one has $\mathcal P_{c,u}[\overline U_{\kappa,M}](x)=M\big(1-\chi M^{m-1}V_u(x)-(M^\alpha-\chi M^{m+\gamma-1})\big)$, which is therefore $\le0$ in each of the two parameter regimes just described. At every $x$ with $e^{-\kappa x}<M$, for $\kappa\ne0$ and $c=\kappa+\kappa^{-1}$ and with $E=e^{-\kappa x}$,
--   $$\mathcal P_{c,u}[\overline U_{\kappa,M}](x)=-E\cdot E^\alpha-\chi mE^{m-1}V_u'(x)(-\kappa E)+E\big(-\chi E^{m-1}V_u(x)+\chi E^{m+\gamma-1}\big),$$
--   and this is conditionally $\le0$, namely under the hypothesis that $-\chi mE^{m-1}V_u'(x)(-\kappa E)+E(-\chi E^{m-1}V_u(x)+\chi E^{m+\gamma-1})\le E\cdot E^\alpha$.
--
--   Auxiliary facts, local-uniform convergence and fixed points. Local-uniform convergence implies pointwise convergence and its limit is unique. If $\mathcal T$ is continuous in the local-uniform topology on a family, a sequence $(f_n)$ in the family converges locally uniformly to a member $f$ of the family, and $\mathcal Tf_n\to f$ locally uniformly, then $\mathcal Tf=f$. Finally, if the range of $\mathcal T$ is locally uniformly sequentially compact on the family, $\mathcal T$ is continuous on the family in the local-uniform topology, and a sequence $f_n$ in the family is locally uniformly asymptotically fixed by $\mathcal T$, then there is a member $U$ of the family with $\mathcal TU=U$.
--
--   This bundle supplies the vocabulary and the elementary estimates needed to build traveling waves of the chemotaxis system with logistic growth by a fixed-point argument. It fixes the Cauchy-problem notions, the frozen-coefficient wave operators in which the signal is computed from a given density, the exponential upper and lower barriers with their one-sided slopes at the interface, the trapping sets of profiles between the barriers, and the abstract compactness-and-continuity criterion that turns approximate fixed points in the local-uniform topology into a genuine fixed point. It also records the heat-semigroup, weighted-derivative and Jensen-type estimates only as propositions to be assumed or proved elsewhere.
--
--   See also TW Lemma 4.1 (interface).
-- source:
--   Chemotaxis/Paper1/TravelingWaveEstimatesBase.lean, lines 27-3500, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c7.hex_2e.Def_Chemotaxis_PDE_Interval_HeatKernelLpEstimates
import Definitions.hex_6f.hex_49.Def_Chemotaxis_PDE_Interval_LeibnizRule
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
def NonnegativeInitialDatum (u₀ : ℝ → ℝ) : Prop :=
  IsCUnifBdd u₀ ∧ ∀ x, 0 ≤ u₀ x
/-- The paper's phase-space hypothesis `C_unif^b(R)`: bounded and uniformly
continuous.  This is stronger than the repository's historical
`IsCUnifBdd`, which records only bounded continuity. -/
def PaperCUnifBdd (f : ℝ → ℝ) : Prop :=
  UniformContinuous f ∧ IsBddFun f
/-- Paper-faithful nonnegative Cauchy datum. -/
def PaperNonnegativeInitialDatum (u₀ : ℝ → ℝ) : Prop :=
  PaperCUnifBdd u₀ ∧ ∀ x, 0 ≤ u₀ x
def UniformlyPositive (u₀ : ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∀ x, δ ≤ u₀ x
def StrictlyPositiveAtLeft (u₀ : ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∀ᶠ x in atBot, δ ≤ u₀ x
def HasInitialDatum (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop :=
  ∀ x, u 0 x = u₀ x
/-- Uniform right trace at the initial time.  This prevents a function that
has merely been assigned the datum at `t = 0` from jumping to an unrelated
classical solution for every `t > 0`. -/
def HasUniformInitialTrace (u : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t x, 0 ≤ t → t < δ → |u t x - u₀ x| < ε
def IsGlobalCauchySolutionFrom
    (p : CMParams) (u₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsGlobalClassicalSolution p u v ∧
    HasInitialDatum u u₀ ∧
    HasUniformInitialTrace u u₀ ∧
    ∀ t x, 0 < t → 0 < u t x
/-- The Cauchy-solution notion used by Proposition 1.1.  Unlike the
strictly-positive notion above, this one includes the zero solution, exactly
as the paper's quantification over arbitrary nonnegative BUC data requires. -/
def IsGlobalNonnegativeCauchySolutionFrom
    (p : CMParams) (u₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsGlobalClassicalSolution p u v ∧
    HasInitialDatum u u₀ ∧
    HasUniformInitialTrace u u₀ ∧
    ∀ t x, 0 ≤ t → 0 ≤ u t x
def UniformEventuallyBounded (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ M, ∀ᶠ t in atTop, ∀ x, |u t x| ≤ M
def UniformLimsupLe (u : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, u t x ≤ L + ε
def UniformConvergesToConstant (u : ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ T, ∀ t x, T ≤ t → |u t x - a| < ε
def HasWaveRightTailAsymptotic (c κ₁ : ℝ) (U : ℝ → ℝ) : Prop :=
  Tendsto
    (fun x => Real.exp ((κ₁ - kappa c) * x) *
      (U x / Real.exp (-(kappa c) * x) - 1))
    atTop (𝓝 0)
def ShenUpperBoundNegative (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧ U x < max 1 (Real.exp (-(kappa c) * x))
def ShenUpperBoundPositive (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x, 0 < U x ∧
    U x < min ((1 / (1 - p.χ)) ^ (1 / p.α)) (Real.exp (-(kappa c) * x))
def WeightedL2InitialCloseness (η : ℝ) (u₀ U : ℝ → ℝ) : Prop :=
  Integrable (fun x : ℝ => Real.exp (2 * η * x) * |u₀ x - U x| ^ 2)
def WeightedL2MovingFrameConvergence
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  Tendsto
    (fun t : ℝ =>
      ∫ x : ℝ, Real.exp (2 * η * x) * |u t x - U (x - c * t)| ^ 2)
    atTop (𝓝 0)
def UniformMovingFrameConvergence
    (c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ T, ∀ t x, T ≤ t → |u t x - U (x - c * t)| < ε
/-- A continuous real function with finite limits at both ends is uniformly
continuous, even when the two limiting values differ. -/
theorem uniformContinuous_of_continuous_tendsto_atBot_atTop
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (hbot : Tendsto f atBot (𝓝 a))
    (htop : Tendsto f atTop (𝓝 b)) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hleft_ev : ∀ᶠ x in atBot, f x ∈ Metric.ball a (ε / 4) :=
    hbot.eventually (Metric.ball_mem_nhds a hε4)
  have hright_ev : ∀ᶠ x in atTop, f x ∈ Metric.ball b (ε / 4) :=
    htop.eventually (Metric.ball_mem_nhds b hε4)
  rcases (eventually_atBot.1 hleft_ev) with ⟨A, hA⟩
  rcases (eventually_atTop.1 hright_ev) with ⟨B, hB⟩
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (A - 2) (B + 2)) hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨δ₀, hδ₀, hlocal⟩
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, ?_⟩
  intro x y hxy
  have hxyδ₀ : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy1 : |x - y| < 1 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hxy (min_le_right _ _)
  have hxy_parts := abs_lt.mp hxy1
  by_cases hxleft : x < A - 1
  · have hxA : x ≤ A := by linarith
    have hyA : y ≤ A := by linarith
    have hxball := hA x hxA
    have hyball := hA y hyA
    have htri := dist_triangle (f x) a (f y)
    rw [Metric.mem_ball] at hxball hyball
    rw [dist_comm a (f y)] at htri
    linarith
  · by_cases hxright : B + 1 < x
    · have hBx : B ≤ x := by linarith
      have hBy : B ≤ y := by linarith
      have hxball := hB x hBx
      have hyball := hB y hBy
      have htri := dist_triangle (f x) b (f y)
      rw [Metric.mem_ball] at hxball hyball
      rw [dist_comm b (f y)] at htri
      linarith
    · have hxI : x ∈ Set.Icc (A - 2) (B + 2) := by
        constructor <;> linarith
      have hyI : y ∈ Set.Icc (A - 2) (B + 2) := by
        constructor <;> linarith
      exact hlocal x hxI y hyI hxyδ₀
theorem travelingWave_U_uniformContinuous
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hU_cont : Continuous U) :
    UniformContinuous U :=
  uniformContinuous_of_continuous_tendsto_atBot_atTop
    hU_cont hTW.lim_neg_inf.1 hTW.lim_pos_inf.1
structure HeatSemigroupEstimateData where
  lpNorm : ℝ → (ℝ → ℝ) → ℝ
  lqNorm : ℝ → (ℝ → ℝ) → ℝ
  linftyNorm : (ℝ → ℝ) → ℝ
  gradientNorm : ℝ → (ℝ → ℝ) → ℝ
  semigroup : ℝ → (ℝ → ℝ) → ℝ → ℝ
  divergenceSemigroup : ℝ → (ℝ → ℝ) → ℝ → ℝ
def Lemma_2_1 (S : HeatSemigroupEstimateData) : Prop :=
  ∀ p q : ℝ, 1 < p → p ≤ q →
    (∃ Cpq > 0, ∀ t > 0, ∀ u : ℝ → ℝ,
      S.lqNorm q (S.semigroup t u) ≤
        Cpq * t ^ (-(1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * S.lpNorm p u) ∧
    (∃ Cpq > 0, ∀ t > 0, ∀ u : ℝ → ℝ,
      S.gradientNorm q (S.semigroup t u) ≤
        Cpq * t ^ (-(1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / p - 1 / q)) *
          Real.exp (-t) * S.lpNorm p u) ∧
    (∃ Cp > 0, ∀ t > 0, ∀ u : ℝ → ℝ,
      S.linftyNorm (S.divergenceSemigroup t u) ≤
        Cp * t ^ (-(1 / 2 : ℝ) - (1 / (2 * p))) *
          Real.exp (-t) * S.lpNorm p u)
def paper1L1Norm (_p : ℝ) (u : ℝ → ℝ) : ℝ := by
  classical
  exact if _hu : Integrable u then ∫ x : ℝ, |u x| else 1
def paper1PointNorm (_q : ℝ) (u : ℝ → ℝ) : ℝ :=
  |u 0|
def paper1L1KernelSmoothingConstant (t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * t)
def paper1SemigroupDamping (t : ℝ) : ℝ :=
  (paper1L1KernelSmoothingConstant t)⁻¹ * Real.exp (-t)
def paper1DivergenceDamping (t : ℝ) : ℝ :=
  (heatSemigroupGradientL1LinftyConstant t)⁻¹ * Real.exp (-t)
def paper1ConcreteSemigroup (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : Integrable u then paper1SemigroupDamping t * modifiedSemigroup t u x else 0
def paper1ConcreteDivergenceSemigroup (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : Integrable u then
    paper1DivergenceDamping t * deriv (fun z : ℝ => modifiedSemigroup t u z) x
  else 0
def paper1ConcreteHeatSemigroupEstimateData : HeatSemigroupEstimateData :=
  { lpNorm := paper1L1Norm
    lqNorm := paper1PointNorm
    linftyNorm := fun u => |u 0|
    gradientNorm := fun _ _ => 0
    semigroup := paper1ConcreteSemigroup
    divergenceSemigroup := paper1ConcreteDivergenceSemigroup }
def paper1BoundedMeasurableInput (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ IsBddFun u
def paper1BoundedMeasurableBound (u : ℝ → ℝ) : ℝ := by
  classical
  exact if hu : IsBddFun u then Classical.choose hu else 1
def paper1BoundedMeasurableNorm (_p : ℝ) (u : ℝ → ℝ) : ℝ :=
  paper1BoundedMeasurableBound u
def paper1BoundedMeasurableSemigroup
    (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : paper1BoundedMeasurableInput u then
    Real.exp (-t) * modifiedSemigroup t u x
  else 0
def paper1BoundedGradientConstant (t : ℝ) : ℝ :=
  2 / Real.sqrt (4 * Real.pi * t)
def paper1BoundedDivergenceDamping (t : ℝ) : ℝ :=
  (paper1BoundedGradientConstant t)⁻¹ * Real.exp (-t)
def paper1BoundedMeasurableDivergenceSemigroup
    (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if _hu : paper1BoundedMeasurableInput u then
    paper1BoundedDivergenceDamping t *
      ∫ y : ℝ,
        Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) x * u y)
  else 0
def paper1BoundedMeasurableHeatSemigroupEstimateData :
    HeatSemigroupEstimateData :=
  { lpNorm := paper1BoundedMeasurableNorm
    lqNorm := paper1PointNorm
    linftyNorm := fun u => |u 0|
    gradientNorm := fun _ _ => 0
    semigroup := paper1BoundedMeasurableSemigroup
    divergenceSemigroup := paper1BoundedMeasurableDivergenceSemigroup }
def PsiDerivativeFormula (u : ℝ → ℝ) (l mu : ℝ) : Prop :=
  ∀ x,
    deriv (fun z => Psi u l mu z) x =
      (-(mu / 2) * Real.exp (-Real.sqrt l * x) *
          (∫ y in Set.Iic x, Real.exp (Real.sqrt l * y) * u y))
        + ((mu / 2) * Real.exp (Real.sqrt l * x) *
          (∫ y in Set.Ioi x, Real.exp (-Real.sqrt l * y) * u y))
theorem Psi_kernel_integrable_of_isCUnifBdd
    {u : ℝ → ℝ} {l : ℝ}
    (hl : 0 < l) (hu : IsCUnifBdd u) (x : ℝ) :
    Integrable
      (fun y : ℝ => Real.exp (-Real.sqrt l * |x - y|) * u y) := by
  rcases hu.2 with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
  exact _root_.Chemotaxis.Paper1.psi_kernel_mul_bounded_integrable hl hM_nonneg hM x
    hu.1.aestronglyMeasurable
structure ExponentialWeight where
  weight : ℝ → ℝ
  smooth : ContDiff ℝ 2 weight
  pos : ∀ x, 0 < weight x
  decay : ∃ k > 0, ∀ x, weight x ≤ Real.exp (-k * |x|)
  deriv_abs_le : ∃ k > 0, ∀ x, |deriv weight x| ≤ k * weight x
  second_deriv_abs_le : ∃ k > 0, ∀ x, |iteratedDeriv 2 weight x| ≤ k * weight x
/-- Paper1 Lemma 2.5, with the paper's "for any sufficiently small
`κ₁`" made explicit as an existential smallness threshold.  The hypotheses
`IsCUnifBdd u`, `0 ≤ u`, and the first/second derivative controls on the
weight are the formal version of the paper's ambient `u ∈ C_b^unif(R)`,
nonnegative density, and the weight condition (2.9). -/
def Lemma_2_5 : Prop :=
  ∀ pExp gamma l mu : ℝ, 1 < pExp → 0 < gamma → 0 < l → 0 < mu →
    ∃ kMax > 0, ∃ C > 0, ∀ k : ℝ, 0 ≤ k → k < kMax →
    ∀ u : ℝ → ℝ, ∀ psi : ExponentialWeight,
      IsCUnifBdd u → (∀ y, 0 ≤ u y) →
      (∀ z, |deriv psi.weight z| ≤ k * psi.weight z) →
      (∀ z, |iteratedDeriv 2 psi.weight z| ≤ k * psi.weight z) →
      Integrable (fun x => (u x) ^ (gamma * pExp) * psi.weight x) →
        Integrable
          (fun x =>
            |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
              psi.weight x) ∧
        ∫ x : ℝ,
            |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
              psi.weight x
          ≤ C * ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x
def KernelConvRpowBound : Prop :=
  ∀ (K f : ℝ → ℝ) (A pExp : ℝ),
    (∀ y, 0 ≤ K y) → (∀ y, 0 ≤ f y) →
      A = ∫ y, K y → 0 < A → 1 ≤ pExp →
        Integrable (fun y => K y * f y) →
          Integrable (fun y => K y * (f y) ^ pExp) →
            Integrable K →
              (∫ y, K y * f y) ^ pExp ≤
                A ^ (pExp - 1) * ∫ y, K y * (f y) ^ pExp
def Lemma_2_5_JensenStep : Prop :=
  ∀ (u : ℝ → ℝ) (l mu pExp : ℝ),
    0 < l → 0 < mu → 1 ≤ pExp →
      IsCUnifBdd u → (∀ y, 0 ≤ u y) →
        ∀ x : ℝ,
          (Psi u l mu x) ^ pExp ≤
            (mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
                ∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp
def frozenElliptic (p : CMParams) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Psi (fun y => (u y) ^ p.γ) 1 1 x
theorem frozenElliptic_nonneg
    (p : CMParams) {u : ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ) :
    0 ≤ frozenElliptic p u x := by
  unfold frozenElliptic
  exact Psi_nonneg one_pos one_pos
    (fun y => Real.rpow_nonneg (hu y) p.γ) x
theorem frozenElliptic_le_of_rpow_le
    (p : CMParams) {u : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hu_cont : Continuous u)
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_rpow_le : ∀ x, (u x) ^ p.γ ≤ M) (x : ℝ) :
    frozenElliptic p u x ≤ M := by
  unfold frozenElliptic
  have hle := Psi_le_const_general_of_nonneg_le one_pos one_pos hM
    (hu_cont.rpow_const (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ)))
    (fun y => Real.rpow_nonneg (hu_nonneg y) p.γ)
    hu_rpow_le x
  simpa only [div_one, one_mul] using hle
theorem rpow_cunif_bdd_of_nonneg
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) :
    IsCUnifBdd (fun y => (u y) ^ p.γ) := by
  rcases hu.2 with ⟨M, hM⟩
  have hγ_nonneg : 0 ≤ p.γ := by linarith [p.hγ]
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
  refine ⟨?_, ⟨M ^ p.γ, ?_⟩⟩
  · exact hu.1.rpow_const (fun y => Or.inr hγ_nonneg)
  · intro y
    rw [abs_of_nonneg (Real.rpow_nonneg (hu_nonneg y) p.γ)]
    exact Real.rpow_le_rpow (hu_nonneg y)
      (by simpa [abs_of_nonneg (hu_nonneg y)] using hM y) hγ_nonneg
theorem frozenElliptic_ode
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    iteratedDeriv 2 (frozenElliptic p u) x -
        frozenElliptic p u x + (u x) ^ p.γ = 0 := by
  unfold frozenElliptic
  simpa using
    (Psi_elliptic_ode (u := fun y => (u y) ^ p.γ) (l := 1) (mu := 1)
      one_pos one_pos (rpow_cunif_bdd_of_nonneg p hu hu_nonneg)
      (fun y => Real.rpow_nonneg (hu_nonneg y) p.γ) x)
theorem frozenElliptic_iteratedDeriv_two_eq
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    iteratedDeriv 2 (frozenElliptic p u) x =
        frozenElliptic p u x - (u x) ^ p.γ := by
  have h := frozenElliptic_ode p hu hu_nonneg x
  linarith
theorem frozenElliptic_deriv_deriv_eq
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    deriv (deriv (frozenElliptic p u)) x =
        frozenElliptic p u x - (u x) ^ p.γ := by
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
    frozenElliptic_iteratedDeriv_two_eq p hu hu_nonneg x
theorem frozenElliptic_deriv_differentiableAt
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    DifferentiableAt ℝ (deriv (frozenElliptic p u)) x := by
  unfold frozenElliptic
  exact Psi_deriv_differentiableAt one_pos one_pos
    (rpow_cunif_bdd_of_nonneg p hu hu_nonneg) x
theorem frozenElliptic_deriv_abs_le
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    |deriv (frozenElliptic p u) x| ≤ frozenElliptic p u x := by
  unfold frozenElliptic
  simpa using
    (Psi_deriv_abs_le_general
      (u := fun y => (u y) ^ p.γ) (l := 1) (mu := 1)
      one_pos one_pos (rpow_cunif_bdd_of_nonneg p hu hu_nonneg)
      (fun y => Real.rpow_nonneg (hu_nonneg y) p.γ) x)
def frozenWaveOperator (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    iteratedDeriv 2 W x + c * deriv W x
      - p.χ *
        deriv (fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y) x
      + W x * (1 - (W x) ^ p.α)
def paperWaveOperator (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    let V := frozenElliptic p u
    iteratedDeriv 2 W x + c * deriv W x
      - p.χ * p.m * (W x) ^ (p.m - 1) * deriv V x * deriv W x
      + W x * (1 - p.χ * (W x) ^ (p.m - 1) * V x
        - ((W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1)))
theorem paperWaveOperator_const_eq
    (p : CMParams) {c M : ℝ} {u : ℝ → ℝ}
    (_hu : IsCUnifBdd u) (_hu_nonneg : ∀ x, 0 ≤ u x) (x : ℝ) :
    paperWaveOperator p c u (fun _ => M) x =
      M * (1 - p.χ * M ^ (p.m - 1) * frozenElliptic p u x
        - (M ^ p.α - p.χ * M ^ (p.m + p.γ - 1))) := by
  unfold paperWaveOperator
  simp only [iteratedDeriv_const, deriv_const, show (2 : ℕ) ≠ 0 from by norm_num,
    ite_false, mul_zero, zero_add, add_zero, sub_zero]
/-- Stationary profile obtained after the frozen auxiliary fixed-point step.
This is the exact bridge object needed before producing an `IsTravelingWave`.
The hard analytic work is to prove these fields for the Schauder fixed point. -/
structure FrozenStationaryWaveProfile
    (p : CMParams) (c : ℝ) (U : ℝ → ℝ) : Prop where
  hc : 0 < c
  U_pos : ∀ x, 0 < U x
  stationary_eq : ∀ x, frozenWaveOperator p c U U x = 0
  elliptic_eq :
    ∀ x,
      iteratedDeriv 2 (frozenElliptic p U) x -
          frozenElliptic p U x + (U x) ^ p.γ = 0
  lim_neg_inf :
    Tendsto U atBot (𝓝 1) ∧ Tendsto (frozenElliptic p U) atBot (𝓝 1)
  lim_pos_inf :
    Tendsto U atTop (𝓝 0) ∧ Tendsto (frozenElliptic p U) atTop (𝓝 0)
theorem frozenElliptic_continuous
    (p : CMParams) {U : ℝ → ℝ} (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x) :
    Continuous (frozenElliptic p U) := by
  unfold frozenElliptic
  have hu_rpow := rpow_cunif_bdd_of_nonneg p hU hU_nonneg
  rcases hu_rpow.2 with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have : (fun x => Psi (fun y => (U y) ^ p.γ) 1 1 x) = fun x =>
      1 / 2 * ∫ y, Real.exp (-1 * |x - y|) * (U y) ^ p.γ := by
    ext x; simp [Psi, Real.sqrt_one]
  rw [this]
  have hdiff : Differentiable ℝ (fun x => ∫ y, Real.exp (-1 * |x - y|) * (U y) ^ p.γ) := by
    intro x
    exact (hasDerivAt_integral_exp_neg_mul_abs_sub_general
      (a := 1) one_pos hu_rpow x).differentiableAt
  exact hdiff.continuous.const_mul _
theorem frozenElliptic_differentiable
    (p : CMParams) {U : ℝ → ℝ} (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x) :
    Differentiable ℝ (frozenElliptic p U) := by
  have hu_rpow := rpow_cunif_bdd_of_nonneg p hU hU_nonneg
  intro x
  have hPsi_diff : DifferentiableAt ℝ
      (fun y => 1 / 2 * ∫ z, Real.exp (-1 * |y - z|) * (U z) ^ p.γ) x :=
    ((hasDerivAt_integral_exp_neg_mul_abs_sub_general
      (a := 1) one_pos hu_rpow x).const_mul (1 / 2)).differentiableAt
  have hfun : (fun y => frozenElliptic p U y) =
      (fun y => 1 / 2 * ∫ z, Real.exp (-1 * |y - z|) * (U z) ^ p.γ) := by
    ext y; simp [frozenElliptic, Psi, Real.sqrt_one]
  rwa [show frozenElliptic p U = fun y =>
      1 / 2 * ∫ z, Real.exp (-1 * |y - z|) * (U z) ^ p.γ from hfun]
theorem paperWaveOperator_eq_frozenWaveOperator_add_offdiag
    (p : CMParams) {c : ℝ} {u W : ℝ → ℝ} (x : ℝ)
    (hu_bdd : IsCUnifBdd u) (hu_nonneg : ∀ y, 0 ≤ u y)
    (hW_nonneg : ∀ y, 0 ≤ W y)
    (hW_diff : DifferentiableAt ℝ W x)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p u)) x)
    (_hW_rpow_diff : DifferentiableAt ℝ (fun y => (W y) ^ p.m) x) :
    paperWaveOperator p c u W x =
      frozenWaveOperator p c u W x
        + p.χ * (W x) ^ p.m * ((W x) ^ p.γ - (u x) ^ p.γ) := by
  unfold paperWaveOperator frozenWaveOperator
  simp only
  have hW_pow_deriv : HasDerivAt (fun y => (W y) ^ p.m)
      (deriv W x * p.m * (W x) ^ (p.m - 1)) x :=
    hW_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hV'' := frozenElliptic_deriv_deriv_eq p hu_bdd hu_nonneg x
  have hV_deriv : HasDerivAt (deriv (frozenElliptic p u))
      (frozenElliptic p u x - (u x) ^ p.γ) x := by
    exact hV_diff.hasDerivAt.congr_deriv hV''
  have hprod := hW_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y) =
      (fun y => (W y) ^ p.m) * deriv (frozenElliptic p u) := by
    ext y; simp [Pi.mul_apply]
  have hchem :
      deriv (fun y => (W y) ^ p.m * deriv (frozenElliptic p u) y) x =
        deriv W x * p.m * (W x) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x +
          (W x) ^ p.m * (frozenElliptic p u x - (u x) ^ p.γ) := by
    rw [hfun_eq, hprod.deriv]
  rw [hchem]
  have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
  have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  by_cases hWx_zero : W x = 0
  · have hWm_zero : (W x) ^ p.m = 0 := by
      rw [hWx_zero]
      exact Real.zero_rpow (ne_of_gt hm_pos)
    have hWγ_zero : (W x) ^ p.γ = 0 := by
      rw [hWx_zero]
      exact Real.zero_rpow (ne_of_gt hγ_pos)
    rw [hWm_zero, hWγ_zero, hWx_zero]
    ring_nf
  · have hWx_pos : 0 < W x := lt_of_le_of_ne (hW_nonneg x) (Ne.symm hWx_zero)
    have hpow_m : (W x) ^ p.m = W x * (W x) ^ (p.m - 1) := by
      calc
        (W x) ^ p.m = (W x) ^ (1 + (p.m - 1)) := by
          congr 1
          ring
        _ = (W x) ^ (1 : ℝ) * (W x) ^ (p.m - 1) := by
          rw [Real.rpow_add hWx_pos]
        _ = W x * (W x) ^ (p.m - 1) := by
          rw [Real.rpow_one]
    have hpow_tailγ_nf :
        (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ =
          W x * (W x) ^ (-1 + p.m + p.γ) := by
      calc
        (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ =
            ((W x) ^ (-1 + p.m) * (W x) ^ (1 : ℝ)) * (W x) ^ p.γ := by
          rw [Real.rpow_one]
        _ = (W x) ^ ((-1 + p.m) + 1) * (W x) ^ p.γ := by
          rw [← Real.rpow_add hWx_pos]
        _ = (W x) ^ p.m * (W x) ^ p.γ := by
          congr 2
          ring
        _ = (W x) ^ (p.m + p.γ) := by
          rw [← Real.rpow_add hWx_pos]
        _ = (W x) ^ (1 + (-1 + p.m + p.γ)) := by
          congr 1
          ring
        _ = (W x) ^ (1 : ℝ) * (W x) ^ (-1 + p.m + p.γ) := by
          rw [Real.rpow_add hWx_pos]
        _ = W x * (W x) ^ (-1 + p.m + p.γ) := by
          rw [Real.rpow_one]
    rw [hpow_m]
    ring_nf
    have hchem_tail :
        p.χ * W x * (W x) ^ (-1 + p.m + p.γ) =
          p.χ * (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ := by
      calc
        p.χ * W x * (W x) ^ (-1 + p.m + p.γ) =
            p.χ * (W x * (W x) ^ (-1 + p.m + p.γ)) := by
          ring
        _ = p.χ * ((W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ) := by
          rw [← hpow_tailγ_nf]
        _ = p.χ * (W x) ^ (-1 + p.m) * W x * (W x) ^ p.γ := by
          ring
    nlinarith [hchem_tail]
theorem paperWaveOperator_eq_frozenWaveOperator_at_fixed_point
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ} (x : ℝ)
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_diff : DifferentiableAt ℝ U x)
    (hV_diff : DifferentiableAt ℝ (deriv (frozenElliptic p U)) x)
    (_hU_rpow_diff : DifferentiableAt ℝ (fun y => (U y) ^ p.m) x) :
    paperWaveOperator p c U U x = frozenWaveOperator p c U U x := by
  have h := paperWaveOperator_eq_frozenWaveOperator_add_offdiag p (c := c)
    (u := U) (W := U) x hU hU_nonneg hU_nonneg hU_diff hV_diff _hU_rpow_diff
  have hzero :
      p.χ * (U x) ^ p.m * ((U x) ^ p.γ - (U x) ^ p.γ) = 0 := by
    ring
  simpa [hzero] using h
def IsFrozenSuperSolution (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) : Prop :=
  ∀ x, frozenWaveOperator p c u W x ≤ 0
def IsFrozenSubSolutionOn (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ frozenWaveOperator p c u W x
def IsPaperFrozenSubSolutionOn (p : CMParams) (c : ℝ) (u W : ℝ → ℝ) (s : Set ℝ) :
    Prop :=
  ∀ x ∈ s, 0 ≤ paperWaveOperator p c u W x
def expDecay (κ : ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-(κ * x))
theorem expDecay_pos (κ x : ℝ) :
    0 < expDecay κ x := by
  exact Real.exp_pos _
theorem expDecay_continuous (κ : ℝ) : Continuous (expDecay κ) := by
  unfold expDecay
  exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
theorem expDecay_hasDerivAt (κ x : ℝ) :
    HasDerivAt (expDecay κ) (-κ * expDecay κ x) x := by
  have hlin : HasDerivAt (fun y : ℝ => -κ * y) (-κ) x :=
    by simpa using (hasDerivAt_id x).const_mul (-κ)
  change
    HasDerivAt (fun y : ℝ => Real.exp (-(κ * y)))
      (-κ * Real.exp (-(κ * x))) x
  simpa [expDecay, mul_comm, mul_left_comm, mul_assoc] using hlin.exp
theorem expDecay_deriv (κ x : ℝ) :
    deriv (expDecay κ) x = -κ * expDecay κ x :=
  (expDecay_hasDerivAt κ x).deriv
theorem expDecay_iteratedDeriv_two (κ x : ℝ) :
    iteratedDeriv 2 (expDecay κ) x = κ ^ 2 * expDecay κ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv (expDecay κ)) x = κ ^ 2 * expDecay κ x
  have hderiv :
      deriv (expDecay κ) = fun y => -κ * expDecay κ y := by
    ext y
    exact expDecay_deriv κ y
  rw [hderiv]
  have h :=
    ((expDecay_hasDerivAt κ x).const_mul (-κ)).deriv
  simpa [pow_two, mul_assoc] using h
theorem expDecay_linear_part_eq
    (κ c x : ℝ) :
    iteratedDeriv 2 (expDecay κ) x + c * deriv (expDecay κ) x +
        expDecay κ x =
      (κ ^ 2 - c * κ + 1) * expDecay κ x := by
  rw [expDecay_iteratedDeriv_two, expDecay_deriv]
  ring
theorem expDecay_linear_part_eq_of_kappa_speed
    {κ c x : ℝ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) :
    iteratedDeriv 2 (expDecay κ) x + c * deriv (expDecay κ) x +
        expDecay κ x = 0 := by
  rw [expDecay_linear_part_eq, hc]
  have hzero : κ ^ 2 - (κ + κ⁻¹) * κ + 1 = 0 := by
    field_simp [hκ]
    ring
  rw [hzero]
  ring
def upperBarrier (κ M : ℝ) : ℝ → ℝ :=
  fun x => min M (Real.exp (-κ * x))
theorem upperBarrier_le_M (κ M x : ℝ) :
    upperBarrier κ M x ≤ M :=
  min_le_left _ _
theorem upperBarrier_le_exp (κ M x : ℝ) :
    upperBarrier κ M x ≤ Real.exp (-κ * x) :=
  min_le_right _ _
theorem upperBarrier_eq_M_of_le_exp {κ M x : ℝ}
    (h : M ≤ Real.exp (-κ * x)) :
    upperBarrier κ M x = M := by
  exact min_eq_left h
theorem upperBarrier_eq_exp_of_exp_le {κ M x : ℝ}
    (h : Real.exp (-κ * x) ≤ M) :
    upperBarrier κ M x = Real.exp (-κ * x) := by
  exact min_eq_right h
theorem upperBarrier_eventuallyEq_const_of_lt {κ M x : ℝ}
    (h : M < Real.exp (-κ * x)) :
    upperBarrier κ M =ᶠ[𝓝 x] fun _ : ℝ => M := by
  have hcont : Continuous fun z : ℝ => Real.exp (-κ * z) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hopen : IsOpen {z : ℝ | M < Real.exp (-κ * z)} :=
    isOpen_lt continuous_const hcont
  filter_upwards [hopen.mem_nhds h] with z hz
  exact upperBarrier_eq_M_of_le_exp (le_of_lt hz)
theorem upperBarrier_eventuallyEq_exp_of_lt {κ M x : ℝ}
    (h : Real.exp (-κ * x) < M) :
    upperBarrier κ M =ᶠ[𝓝 x] expDecay κ := by
  have hcont : Continuous fun z : ℝ => Real.exp (-κ * z) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hopen : IsOpen {z : ℝ | Real.exp (-κ * z) < M} :=
    isOpen_lt hcont continuous_const
  filter_upwards [hopen.mem_nhds h] with z hz
  simpa [expDecay] using upperBarrier_eq_exp_of_exp_le (le_of_lt hz)
theorem upperBarrier_deriv_eq_zero_of_const_lt {κ M x : ℝ}
    (h : M < Real.exp (-κ * x)) :
    deriv (upperBarrier κ M) x = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (upperBarrier_eventuallyEq_const_of_lt h)]
  exact deriv_const x M
theorem upperBarrier_deriv_eq_exp_of_lt {κ M x : ℝ}
    (h : Real.exp (-κ * x) < M) :
    deriv (upperBarrier κ M) x = -κ * expDecay κ x := by
  rw [Filter.EventuallyEq.deriv_eq (upperBarrier_eventuallyEq_exp_of_lt h)]
  exact expDecay_deriv κ x
theorem upperBarrier_iteratedDeriv_two_eq_zero_of_const_lt {κ M x : ℝ}
    (h : M < Real.exp (-κ * x)) :
    iteratedDeriv 2 (upperBarrier κ M) x = 0 := by
  have hderiv :
      deriv (upperBarrier κ M) =ᶠ[𝓝 x] deriv (fun _ : ℝ => M) :=
    (upperBarrier_eventuallyEq_const_of_lt h).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [Filter.EventuallyEq.deriv_eq hderiv]
  simp [deriv_const]
theorem upperBarrier_iteratedDeriv_two_eq_exp_of_lt {κ M x : ℝ}
    (h : Real.exp (-κ * x) < M) :
    iteratedDeriv 2 (upperBarrier κ M) x = κ ^ 2 * expDecay κ x := by
  have hderiv :
      deriv (upperBarrier κ M) =ᶠ[𝓝 x] deriv (expDecay κ) :=
    (upperBarrier_eventuallyEq_exp_of_lt h).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [Filter.EventuallyEq.deriv_eq hderiv]
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
    expDecay_iteratedDeriv_two κ x
theorem upperBarrier_eventuallyEq_const_left_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    upperBarrier κ M =ᶠ[𝓝[Set.Iio x] x] fun _ : ℝ => M := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : M < Real.exp (-κ * y) := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : y < x := hy
    nlinarith [hylt, hκ]
  exact upperBarrier_eq_M_of_le_exp hyexp.le
theorem upperBarrier_eventuallyEq_exp_right_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    upperBarrier κ M =ᶠ[𝓝[Set.Ioi x] x] expDecay κ := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : Real.exp (-κ * y) < M := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : x < y := hy
    nlinarith [hylt, hκ]
  simpa [expDecay] using upperBarrier_eq_exp_of_exp_le hyexp.le
theorem upperBarrier_derivWithin_left_eq_zero_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    derivWithin (upperBarrier κ M) (Set.Iio x) x = 0 := by
  have hW : upperBarrier κ M x = (fun _ : ℝ => M) x := by
    exact upperBarrier_eq_M_of_le_exp hx.ge
  rw [Filter.EventuallyEq.derivWithin_eq
    (upperBarrier_eventuallyEq_const_left_of_interface hκ hx) hW]
  exact (hasDerivAt_const (x := x) (c := M)).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Iio x)
theorem upperBarrier_derivWithin_right_eq_exp_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    derivWithin (upperBarrier κ M) (Set.Ioi x) x = -κ * M := by
  have hW : upperBarrier κ M x = expDecay κ x := by
    rw [upperBarrier_eq_exp_of_exp_le hx.le]
    simp [expDecay]
  rw [Filter.EventuallyEq.derivWithin_eq
    (upperBarrier_eventuallyEq_exp_right_of_interface hκ hx) hW]
  have hderiv :=
    (expDecay_hasDerivAt κ x).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi x)
  rw [hderiv]
  have hE : expDecay κ x = M := by
    rw [expDecay]
    rw [← hx]
    congr 1
    ring
  rw [hE]
/-- At the free interface `exp (-κ*x) = M`, the upper barrier has different
one-sided derivatives.  Thus the classical frozen supersolution statement for
`upperBarrier` cannot be an everywhere-smooth statement without treating the
interface separately. -/
theorem not_differentiableAt_upperBarrier_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    ¬ DifferentiableAt ℝ (upperBarrier κ M) x := by
  intro hdiff
  have hleft :=
    upperBarrier_derivWithin_left_eq_zero_of_interface (κ := κ) (M := M) (x := x)
      hκ hx
  have hright :=
    upperBarrier_derivWithin_right_eq_exp_of_interface (κ := κ) (M := M) (x := x)
      hκ hx
  have hleft_deriv :
      derivWithin (upperBarrier κ M) (Set.Iio x) x = deriv (upperBarrier κ M) x :=
    hdiff.derivWithin (uniqueDiffWithinAt_Iio x)
  have hright_deriv :
      derivWithin (upperBarrier κ M) (Set.Ioi x) x = deriv (upperBarrier κ M) x :=
    hdiff.derivWithin (uniqueDiffWithinAt_Ioi x)
  have hzero : -κ * M = 0 := by
    rw [hright_deriv, ← hleft_deriv, hleft] at hright
    exact hright.symm
  have hnonzero : -κ * M ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hκ)) (ne_of_gt hM)
  exact hnonzero hzero
theorem upperBarrier_nonneg {κ M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    0 ≤ upperBarrier κ M x :=
  le_min hM (Real.exp_pos _).le
theorem upperBarrier_pos {κ M : ℝ} (hM : 0 < M) (x : ℝ) :
    0 < upperBarrier κ M x :=
  lt_min hM (Real.exp_pos _)
theorem upperBarrier_continuous (κ M : ℝ) :
    Continuous (upperBarrier κ M) := by
  unfold upperBarrier
  exact continuous_const.min
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
theorem upperBarrier_antitone {κ M : ℝ} (hκ : 0 ≤ κ) :
    Antitone (upperBarrier κ M) := by
  intro x₁ x₂ hx
  unfold upperBarrier
  exact min_le_min le_rfl
    (Real.exp_le_exp.mpr (by nlinarith))
def lowerBarrierRaw (κ κtilde D : ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-κ * x) - D * Real.exp (-κtilde * x)
theorem lowerBarrierRaw_continuous (κ κtilde D : ℝ) :
    Continuous (lowerBarrierRaw κ κtilde D) := by
  have hlinκ : Continuous (fun x : ℝ => (-κ) * x) :=
    continuous_const.mul continuous_id
  have hlinκtilde : Continuous (fun x : ℝ => (-κtilde) * x) :=
    continuous_const.mul continuous_id
  have hκ : Continuous (fun x : ℝ => Real.exp ((-κ) * x)) :=
    Real.continuous_exp.comp hlinκ
  have hκtilde : Continuous (fun x : ℝ => Real.exp ((-κtilde) * x)) :=
    Real.continuous_exp.comp hlinκtilde
  have hD : Continuous (fun _ : ℝ => D) := continuous_const
  change Continuous
    (fun x : ℝ => Real.exp ((-κ) * x) - D * Real.exp ((-κtilde) * x))
  exact hκ.sub (hD.mul hκtilde)
theorem lowerBarrierRaw_hasDerivAt (κ κtilde D x : ℝ) :
    HasDerivAt (lowerBarrierRaw κ κtilde D)
      (-κ * Real.exp (-κ * x) + D * κtilde * Real.exp (-κtilde * x)) x := by
  unfold lowerBarrierRaw
  have hκ :
      HasDerivAt
        (fun y : ℝ => Real.exp (-κ * y))
        (-κ * Real.exp (-κ * x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id x).const_mul κ).neg.exp)
  have hκtilde :
      HasDerivAt
        (fun y : ℝ => D * Real.exp (-κtilde * y))
        (D * (-κtilde * Real.exp (-κtilde * x))) x := by
    have hbase :
        HasDerivAt
          (fun y : ℝ => Real.exp (-κtilde * y))
          (-κtilde * Real.exp (-κtilde * x)) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id x).const_mul κtilde).neg.exp)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbase.const_mul D
  have hsimpa := hκ.sub hκtilde
  first
    | exact hsimpa
    | (have hsimpa := hsimpa;
       simp only [mul_comm, mul_neg, sub_eq_add_neg, neg_mul, mul_left_comm, neg_neg,
                  mul_assoc] at hsimpa ⊢; exact hsimpa)
theorem lowerBarrierRaw_deriv (κ κtilde D x : ℝ) :
    deriv (lowerBarrierRaw κ κtilde D) x =
      -κ * Real.exp (-κ * x) + D * κtilde * Real.exp (-κtilde * x) := by
  exact (lowerBarrierRaw_hasDerivAt κ κtilde D x).deriv
theorem lowerBarrierRaw_second_deriv (κ κtilde D x : ℝ) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x =
      κ ^ 2 * Real.exp (-κ * x) - D * κtilde ^ 2 * Real.exp (-κtilde * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hder_fun :
      deriv (lowerBarrierRaw κ κtilde D) =
        fun y : ℝ =>
          -κ * Real.exp (-κ * y) + D * κtilde * Real.exp (-κtilde * y) := by
    funext y
    exact lowerBarrierRaw_deriv κ κtilde D y
  rw [hder_fun]
  have hκbase :
      HasDerivAt
        (fun y : ℝ => Real.exp (-κ * y))
        (-κ * Real.exp (-κ * x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id x).const_mul κ).neg.exp)
  have hκ :
      HasDerivAt
        (fun y : ℝ => -κ * Real.exp (-κ * y))
        (κ ^ 2 * Real.exp (-κ * x)) x := by
    convert hκbase.const_mul (-κ) using 1 <;> (try rfl)
    ring
  have hκtilde_base :
      HasDerivAt
        (fun y : ℝ => Real.exp (-κtilde * y))
        (-κtilde * Real.exp (-κtilde * x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id x).const_mul κtilde).neg.exp)
  have hκtilde :
      HasDerivAt
        (fun y : ℝ => D * κtilde * Real.exp (-κtilde * y))
        (-(D * κtilde ^ 2 * Real.exp (-κtilde * x))) x := by
    convert hκtilde_base.const_mul (D * κtilde) using 1 <;> (try rfl)
    ring
  have hder := hκ.add hκtilde
  have hsimpa := hder.deriv
  exact hsimpa
theorem lowerBarrierRaw_linear_part_eq
    (κ κtilde D c x : ℝ) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x =
      (κ ^ 2 - c * κ + 1) * Real.exp (-κ * x) -
        D * (κtilde ^ 2 - c * κtilde + 1) *
          Real.exp (-κtilde * x) := by
  rw [lowerBarrierRaw_second_deriv, lowerBarrierRaw_deriv]
  unfold lowerBarrierRaw
  ring
theorem lowerBarrierRaw_linear_part_eq_of_kappa_speed
    {κ κtilde D c x : ℝ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x =
      -D * (κtilde ^ 2 - c * κtilde + 1) *
        Real.exp (-κtilde * x) := by
  rw [lowerBarrierRaw_linear_part_eq, hc]
  have hzero : κ ^ 2 - (κ + κ⁻¹) * κ + 1 = 0 := by
    field_simp [hκ]
    ring
  rw [hzero]
  ring
theorem lowerBarrierRaw_linear_part_eq_speed_denominator
    {κ κtilde D c x : ℝ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) :
    iteratedDeriv 2 (lowerBarrierRaw κ κtilde D) x +
        c * deriv (lowerBarrierRaw κ κtilde D) x +
        lowerBarrierRaw κ κtilde D x =
      D * (c * κtilde - κtilde ^ 2 - 1) *
        Real.exp (-κtilde * x) := by
  rw [lowerBarrierRaw_linear_part_eq_of_kappa_speed hκ hc]
  ring
theorem lowerBarrierRaw_speed_coefficient_neg
    {κ κtilde c : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hκtilde1 : κtilde ≤ 1) (hc : c = κ + κ⁻¹) :
    κtilde ^ 2 - c * κtilde + 1 < 0 := by
  have hinv_gt_one : 1 < κ⁻¹ := (one_lt_inv₀ hκ0).2 hκ1
  have hleft : 0 < κtilde - κ := sub_pos.mpr hgap
  have hright : κtilde - κ⁻¹ < 0 := sub_neg.mpr (lt_of_le_of_lt hκtilde1 hinv_gt_one)
  have hfactor :
      κtilde ^ 2 - c * κtilde + 1 =
        (κtilde - κ) * (κtilde - κ⁻¹) := by
    rw [hc]
    field_simp [ne_of_gt hκ0]
    ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg hleft hright
theorem lowerBarrierRaw_speed_denominator_pos
    {κ κtilde c : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hκtilde1 : κtilde ≤ 1) (hc : c = κ + κ⁻¹) :
    0 < c * κtilde - κtilde ^ 2 - 1 := by
  have h :=
    lowerBarrierRaw_speed_coefficient_neg hκ0 hκ1 hgap hκtilde1 hc
  nlinarith
def lowerBarrierXMinus (κ κtilde D : ℝ) : ℝ :=
  Real.log D / (κtilde - κ)
theorem lowerBarrierRaw_eq_exp_mul (κ κtilde D x : ℝ) :
    lowerBarrierRaw κ κtilde D x =
      Real.exp (-κ * x) * (1 - D * Real.exp (-(κtilde - κ) * x)) := by
  unfold lowerBarrierRaw
  have hexp :
      Real.exp (-κtilde * x) =
        Real.exp (-κ * x) * Real.exp (-(κtilde - κ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring
theorem lowerBarrierRaw_le_exp {κ κtilde D x : ℝ} (hD : 0 ≤ D) :
    lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) := by
  unfold lowerBarrierRaw
  have hnonneg : 0 ≤ D * Real.exp (-κtilde * x) :=
    mul_nonneg hD (Real.exp_pos _).le
  linarith
theorem lowerBarrierRaw_pos_of_xminus_lt
    {κ κtilde D x : ℝ} (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hx : lowerBarrierXMinus κ κtilde D < x) :
    0 < lowerBarrierRaw κ κtilde D x := by
  rw [lowerBarrierRaw_eq_exp_mul]
  apply mul_pos (Real.exp_pos _)
  have hlog_lt : Real.log D < (κtilde - κ) * x := by
    rw [lowerBarrierXMinus] at hx
    simpa [mul_comm] using (div_lt_iff₀ hgap).mp hx
  have hexp_lt :
      Real.exp (Real.log D + (-(κtilde - κ) * x)) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by linarith)
  have hDexp_lt : D * Real.exp (-(κtilde - κ) * x) < 1 := by
    simpa [Real.exp_add, Real.exp_log hD] using hexp_lt
  linarith
def lowerBarrierXPlus (κ κtilde D : ℝ) : ℝ :=
  Real.log (κtilde * D / κ) / (κtilde - κ)
theorem lowerBarrierXMinus_lt_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    lowerBarrierXMinus κ κtilde D < lowerBarrierXPlus κ κtilde D := by
  have harg_pos : 0 < κtilde * D / κ := by
    have hκtilde_pos : 0 < κtilde := by linarith
    positivity
  have hD_lt_arg : D < κtilde * D / κ := by
    rw [lt_div_iff₀ hκ]
    nlinarith
  unfold lowerBarrierXMinus lowerBarrierXPlus
  rw [div_lt_div_iff_of_pos_right hgap]
  exact Real.log_lt_log hD hD_lt_arg
theorem lowerBarrierXMinus_nonneg_of_one_le_D
    {κ κtilde D : ℝ} (hgap : 0 < κtilde - κ) (hD : 1 ≤ D) :
    0 ≤ lowerBarrierXMinus κ κtilde D := by
  unfold lowerBarrierXMinus
  exact div_nonneg (Real.log_nonneg hD) hgap.le
theorem lowerBarrierRaw_deriv_nonpos_of_xplus_le
    {κ κtilde D x : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hx : lowerBarrierXPlus κ κtilde D ≤ x) :
    deriv (lowerBarrierRaw κ κtilde D) x ≤ 0 := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have harg_pos : 0 < κtilde * D / κ := by positivity
  have hlog_le : Real.log (κtilde * D / κ) ≤ (κtilde - κ) * x := by
    rw [lowerBarrierXPlus] at hx
    simpa [mul_comm] using (div_le_iff₀ hgap).mp hx
  have hexp_le :
      Real.exp (Real.log (κtilde * D / κ) + (-(κtilde - κ) * x)) ≤
        Real.exp 0 :=
    Real.exp_le_exp.mpr (by linarith)
  have hcrit_le :
      D * κtilde * Real.exp (-(κtilde - κ) * x) ≤ κ := by
    have hle :
        (κtilde * D / κ) * Real.exp (-(κtilde - κ) * x) ≤ 1 := by
      simpa [Real.exp_add, Real.exp_log harg_pos] using hexp_le
    have hκ_nonneg : 0 ≤ κ := hκ.le
    have hmul := mul_le_mul_of_nonneg_right hle hκ_nonneg
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκ_ne] at hmul
    convert hmul using 1
    ring_nf
  rw [lowerBarrierRaw_deriv]
  have hexp :
      Real.exp (-κtilde * x) =
        Real.exp (-κ * x) * Real.exp (-(κtilde - κ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith [Real.exp_pos (-κ * x)]
theorem lowerBarrierRaw_deriv_nonneg_of_le_xplus
    {κ κtilde D x : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hx : x ≤ lowerBarrierXPlus κ κtilde D) :
    0 ≤ deriv (lowerBarrierRaw κ κtilde D) x := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have harg_pos : 0 < κtilde * D / κ := by positivity
  have hlog_ge : Real.log (κtilde * D / κ) ≥ (κtilde - κ) * x := by
    rw [lowerBarrierXPlus] at hx
    simpa [mul_comm] using (le_div_iff₀ hgap).mp hx
  have hexp_ge :
      Real.exp 0 ≤
        Real.exp (Real.log (κtilde * D / κ) + (-(κtilde - κ) * x)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcrit_ge :
      κ ≤ D * κtilde * Real.exp (-(κtilde - κ) * x) := by
    have hle :
        1 ≤ (κtilde * D / κ) * Real.exp (-(κtilde - κ) * x) := by
      simpa [Real.exp_add, Real.exp_log harg_pos] using hexp_ge
    have hκ_nonneg : 0 ≤ κ := hκ.le
    have hmul := mul_le_mul_of_nonneg_right hle hκ_nonneg
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκ_ne] at hmul
    convert hmul using 1
    ring_nf
  rw [lowerBarrierRaw_deriv]
  have hexp :
      Real.exp (-κtilde * x) =
        Real.exp (-κ * x) * Real.exp (-(κtilde - κ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith [Real.exp_pos (-κ * x)]
theorem lowerBarrierRaw_pos_at_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    0 < lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) :=
  lowerBarrierRaw_pos_of_xminus_lt hgap hD
    (lowerBarrierXMinus_lt_xplus hκ hgap hD)
def lowerBarrierPlateau (κ κtilde D : ℝ) : ℝ → ℝ :=
  fun x =>
    if x ≤ lowerBarrierXPlus κ κtilde D then
      lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D)
    else
      lowerBarrierRaw κ κtilde D x
theorem lowerBarrierPlateau_eq_const_of_le
    {κ κtilde D x : ℝ} (hx : x ≤ lowerBarrierXPlus κ κtilde D) :
    lowerBarrierPlateau κ κtilde D x =
      lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) := by
  simp [lowerBarrierPlateau, hx]
theorem lowerBarrierPlateau_eq_raw_of_xplus_lt
    {κ κtilde D x : ℝ} (hx : lowerBarrierXPlus κ κtilde D < x) :
    lowerBarrierPlateau κ κtilde D x = lowerBarrierRaw κ κtilde D x := by
  simp [lowerBarrierPlateau, not_le.mpr hx]
theorem lowerBarrierPlateau_pos
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (x : ℝ) :
    0 < lowerBarrierPlateau κ κtilde D x := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    exact lowerBarrierRaw_pos_at_xplus hκ hgap hD
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]
    exact lowerBarrierRaw_pos_of_xminus_lt hgap hD
      (lt_trans (lowerBarrierXMinus_lt_xplus hκ hgap hD) hxlt)
theorem lowerBarrierPlateau_le_exp
    {κ κtilde D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (x : ℝ) :
    lowerBarrierPlateau κ κtilde D x ≤ Real.exp (-κ * x) := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    have hraw_le :
        lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) ≤
          Real.exp (-κ * lowerBarrierXPlus κ κtilde D) :=
      lowerBarrierRaw_le_exp hD
    have hexp_le :
        Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ Real.exp (-κ * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hκ (sub_nonneg.mpr hx)]
    exact le_trans hraw_le hexp_le
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt]
    exact lowerBarrierRaw_le_exp hD
theorem lowerBarrierPlateau_le_exp_xplus
    {κ κtilde D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (x : ℝ) :
    lowerBarrierPlateau κ κtilde D x ≤
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D) := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
    exact lowerBarrierRaw_le_exp hD
  · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    calc
      lowerBarrierPlateau κ κtilde D x ≤ Real.exp (-κ * x) :=
        lowerBarrierPlateau_le_exp hκ hD x
      _ ≤ Real.exp (-κ * lowerBarrierXPlus κ κtilde D) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hκ (sub_nonneg.mpr hxlt.le)]
def InWaveTrapSet (κ M : ℝ) (u : ℝ → ℝ) : Prop :=
  IsCUnifBdd u ∧ ∀ x, 0 ≤ u x ∧ u x ≤ upperBarrier κ M x
def NonincreasingProfile (u : ℝ → ℝ) : Prop :=
  Antitone u
def InMonotoneWaveTrapSet (κ M : ℝ) (u : ℝ → ℝ) : Prop :=
  InWaveTrapSet κ M u ∧ NonincreasingProfile u
theorem IsBddFun.zero :
    IsBddFun (fun _ : ℝ => (0 : ℝ)) := by
  exact ⟨0, by simp⟩
theorem IsCUnifBdd.zero :
    IsCUnifBdd (fun _ : ℝ => (0 : ℝ)) := by
  exact ⟨continuous_const, IsBddFun.zero⟩
theorem ContDiff.two_shift
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (a : ℝ) :
    ContDiff ℝ 2 (fun x => u (x + a)) := by
  exact hu.comp (contDiff_id.add contDiff_const)
theorem InWaveTrapSet.cunif_bdd {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) :
    IsCUnifBdd u :=
  h.1
theorem InWaveTrapSet.nonneg {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    0 ≤ u x :=
  (h.2 x).1
theorem InWaveTrapSet.le_upperBarrier {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ upperBarrier κ M x :=
  (h.2 x).2
theorem InWaveTrapSet.le_M {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ M :=
  le_trans (h.le_upperBarrier x) (min_le_left _ _)
theorem InWaveTrapSet.le_exp {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ Real.exp (-κ * x) :=
  le_trans (h.le_upperBarrier x) (min_le_right _ _)
theorem InWaveTrapSet.rpow_le_M
    {κ M : ℝ} {u : ℝ → ℝ} {a : ℝ}
    (h : InWaveTrapSet κ M u) (ha : 0 ≤ a) (x : ℝ) :
    (u x) ^ a ≤ M ^ a :=
  Real.rpow_le_rpow (h.nonneg x) (h.le_M x) ha
theorem frozenElliptic_nonneg_of_inWaveTrapSet
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hu : InWaveTrapSet κ M u) (x : ℝ) :
    0 ≤ frozenElliptic p u x :=
  frozenElliptic_nonneg p hu.nonneg x
theorem frozenElliptic_le_rpow_of_inWaveTrapSet
    (p : CMParams) {κ M : ℝ} {u : ℝ → ℝ}
    (hM : 0 < M) (hu : InWaveTrapSet κ M u) (x : ℝ) :
    frozenElliptic p u x ≤ M ^ p.γ :=
  frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hM.le p.γ)
    hu.cunif_bdd.1 hu.nonneg
    (fun y => hu.rpow_le_M (by linarith [p.hγ]) y) x
theorem paperWaveOperator_const_nonpos_neg
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (_hκ : 0 < κ) (hM : 1 ≤ M)
    (hu : InWaveTrapSet κ M u) (x : ℝ) :
    paperWaveOperator p c u (fun _ => M) x ≤ 0 := by
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x]
  have hM_pos : 0 < M := by linarith
  have hV_le : frozenElliptic p u x ≤ M ^ p.γ :=
    frozenElliptic_le_of_rpow_le p
      (Real.rpow_nonneg hM_pos.le p.γ) hu.cunif_bdd.1 hu.nonneg
      (fun y => hu.rpow_le_M (by linarith [p.hγ]) y) x
  have hchem : -p.χ * M ^ (p.m - 1) * frozenElliptic p u x ≤
      -p.χ * M ^ (p.m + p.γ - 1) := by
    have h1 : 0 ≤ -p.χ := by linarith
    have h2 : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM_pos.le _
    have h3 : M ^ (p.m - 1) * frozenElliptic p u x ≤
        M ^ (p.m - 1) * M ^ p.γ :=
      mul_le_mul_of_nonneg_left hV_le h2
    have h4 : M ^ (p.m - 1) * M ^ p.γ = M ^ (p.m + p.γ - 1) := by
      rw [← Real.rpow_add hM_pos]
      congr 1; ring
    calc -p.χ * M ^ (p.m - 1) * frozenElliptic p u x
          = -p.χ * (M ^ (p.m - 1) * frozenElliptic p u x) := by ring
      _ ≤ -p.χ * (M ^ (p.m - 1) * M ^ p.γ) :=
            mul_le_mul_of_nonneg_left h3 h1
      _ = -p.χ * M ^ (p.m + p.γ - 1) := by rw [h4]
  have hα_le : M ^ p.α ≤ M ^ (p.m + p.γ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hM hα
  have hlogistic : M ^ p.α ≥ 1 :=
    Real.one_le_rpow hM (by linarith [p.hα])
  apply mul_nonpos_of_nonneg_of_nonpos hM_pos.le
  nlinarith
theorem one_le_one_sub_chi_mul_M_rpow_alpha
    (p : CMParams) {M : ℝ} (hχ : p.χ < 1)
    (hM : 0 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M) :
    1 ≤ (1 - p.χ) * M ^ p.α := by
  have _ := hM
  have hden_pos : 0 < 1 - p.χ := by linarith
  have hbase_pos : 0 < 1 / (1 - p.χ) := div_pos one_pos hden_pos
  have hα_pos : 0 < p.α := lt_of_lt_of_le one_pos p.hα
  have hpow_le :
      (1 / (1 - p.χ)) ≤ M ^ p.α := by
    calc
      1 / (1 - p.χ)
          = ((1 / (1 - p.χ)) ^ (1 / p.α)) ^ p.α := by
              rw [← Real.rpow_mul hbase_pos.le]
              have hα_ne : p.α ≠ 0 := ne_of_gt hα_pos
              have hmul_exp : (1 / p.α) * p.α = 1 := by
                field_simp [hα_ne]
              rw [hmul_exp, Real.rpow_one]
      _ ≤ M ^ p.α :=
          Real.rpow_le_rpow
            (Real.rpow_nonneg hbase_pos.le _) hMchi
            (le_of_lt hα_pos)
  have hmul := mul_le_mul_of_nonneg_left hpow_le hden_pos.le
  have hleft : (1 - p.χ) * (1 / (1 - p.χ)) = 1 := by
    field_simp [ne_of_gt hden_pos]
  nlinarith
theorem paperWaveOperator_const_nonpos_pos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ_nonneg : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hM : 1 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M)
    (hu : InWaveTrapSet κ M u) (x : ℝ) :
    paperWaveOperator p c u (fun _ => M) x ≤ 0 := by
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x]
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM
  have hχ_lt_one : p.χ < 1 := lt_of_lt_of_le hχ (chiStar_le_one p)
  have hmain :
      1 ≤ (1 - p.χ) * M ^ p.α :=
    one_le_one_sub_chi_mul_M_rpow_alpha p hχ_lt_one hM_nonneg hMchi
  have hV_nonneg : 0 ≤ frozenElliptic p u x :=
    frozenElliptic_nonneg p hu.nonneg x
  have hpow_nonneg : 0 ≤ M ^ (p.m - 1) :=
    Real.rpow_nonneg hM_nonneg (p.m - 1)
  have hVterm :
      -p.χ * M ^ (p.m - 1) * frozenElliptic p u x ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hχ_nonneg) hpow_nonneg)
      hV_nonneg
  have hpow_eq : M ^ (p.m + p.γ - 1) = M ^ p.α := by
    rw [hα]
  have hinside :
      1 - p.χ * M ^ (p.m - 1) * frozenElliptic p u x -
          (M ^ p.α - p.χ * M ^ (p.m + p.γ - 1)) ≤ 0 := by
    rw [hpow_eq]
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos hM_nonneg hinside
theorem paperWaveOperator_upperBarrier_const_region_eq
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    {x : ℝ} (hx : M < Real.exp (-κ * x)) :
    paperWaveOperator p c u (upperBarrier κ M) x =
      M * (1 - p.χ * M ^ (p.m - 1) * frozenElliptic p u x
        - (M ^ p.α - p.χ * M ^ (p.m + p.γ - 1))) := by
  unfold paperWaveOperator
  rw [upperBarrier_iteratedDeriv_two_eq_zero_of_const_lt hx,
    upperBarrier_deriv_eq_zero_of_const_lt hx,
    upperBarrier_eq_M_of_le_exp (le_of_lt hx)]
  ring
theorem paperWaveOperator_upperBarrier_const_region_nonpos_neg
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ : p.χ ≤ 0) (hα : p.α ≤ p.m + p.γ - 1)
    (hκ : 0 < κ) (hM : 1 ≤ M)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hx : M < Real.exp (-κ * x)) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  have hconst := paperWaveOperator_const_nonpos_neg
    p (c := c) hχ hα hκ hM hu x
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x] at hconst
  rw [paperWaveOperator_upperBarrier_const_region_eq p hx]
  exact hconst
theorem paperWaveOperator_upperBarrier_const_region_nonpos_pos
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hχ_nonneg : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hM : 1 ≤ M)
    (hMchi : (1 / (1 - p.χ)) ^ (1 / p.α) ≤ M)
    (hu : InWaveTrapSet κ M u) {x : ℝ}
    (hx : M < Real.exp (-κ * x)) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  have hconst := paperWaveOperator_const_nonpos_pos
    p (c := c) hχ_nonneg hχ hα hM hMchi hu x
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x] at hconst
  rw [paperWaveOperator_upperBarrier_const_region_eq p hx]
  exact hconst
theorem paperWaveOperator_upperBarrier_exp_region_eq_of_kappa_speed
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹)
    {x : ℝ} (hx : Real.exp (-κ * x) < M) :
    paperWaveOperator p c u (upperBarrier κ M) x =
      -expDecay κ x * (expDecay κ x) ^ p.α
        - p.χ * p.m * (expDecay κ x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * (-κ * expDecay κ x)
        + expDecay κ x *
          (-p.χ * (expDecay κ x) ^ (p.m - 1) *
            frozenElliptic p u x
          + p.χ * (expDecay κ x) ^ (p.m + p.γ - 1)) := by
  unfold paperWaveOperator
  rw [upperBarrier_iteratedDeriv_two_eq_exp_of_lt hx,
    upperBarrier_deriv_eq_exp_of_lt hx,
    upperBarrier_eq_exp_of_exp_le (le_of_lt hx)]
  simp only [expDecay]
  have hexp : Real.exp (-κ * x) = Real.exp (-(κ * x)) := by
    congr 1
    ring
  rw [hexp]
  have hlin :
      κ ^ 2 * Real.exp (-(κ * x)) + c * (-κ * Real.exp (-(κ * x))) +
          Real.exp (-(κ * x)) = 0 := by
    have h := expDecay_linear_part_eq_of_kappa_speed
      (κ := κ) (c := c) (x := x) hκ hc
    simpa [expDecay, expDecay_iteratedDeriv_two, expDecay_deriv] using h
  nlinarith
theorem paperWaveOperator_upperBarrier_exp_region_nonpos_of_dominance
    (p : CMParams) {c κ M : ℝ} {u : ℝ → ℝ}
    (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹)
    {x : ℝ} (hx : Real.exp (-κ * x) < M)
    (hdom :
      -p.χ * p.m * (expDecay κ x) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x * (-κ * expDecay κ x)
        + expDecay κ x *
          (-p.χ * (expDecay κ x) ^ (p.m - 1) *
            frozenElliptic p u x
          + p.χ * (expDecay κ x) ^ (p.m + p.γ - 1)) ≤
        expDecay κ x * (expDecay κ x) ^ p.α) :
    paperWaveOperator p c u (upperBarrier κ M) x ≤ 0 := by
  rw [paperWaveOperator_upperBarrier_exp_region_eq_of_kappa_speed p hκ hc hx]
  nlinarith
theorem InWaveTrapSet.zero {κ M : ℝ} (hM : 0 ≤ M) :
    InWaveTrapSet κ M (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨IsCUnifBdd.zero, ?_⟩
  intro x
  exact ⟨le_rfl, upperBarrier_nonneg hM x⟩
theorem InMonotoneWaveTrapSet.trap
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) :
    InWaveTrapSet κ M u :=
  h.1
theorem InMonotoneWaveTrapSet.antitone
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) :
    Antitone u :=
  h.2
theorem InMonotoneWaveTrapSet.nonneg
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    0 ≤ u x :=
  h.trap.nonneg x
theorem InMonotoneWaveTrapSet.le_upperBarrier
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ upperBarrier κ M x :=
  h.trap.le_upperBarrier x
theorem InMonotoneWaveTrapSet.zero {κ M : ℝ} (hM : 0 ≤ M) :
    InMonotoneWaveTrapSet κ M (fun _ : ℝ => (0 : ℝ)) := by
  exact ⟨InWaveTrapSet.zero hM, antitone_const⟩
/-- Local-uniform convergence on compact intervals of the line.  This is the
topology used in the Schauder step of the traveling-wave construction. -/
def LocallyUniformConverges
    (fs : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ R > 0, ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ x : ℝ, x ∈ Set.Icc (-R) R → |fs n x - f x| < ε
theorem LocallyUniformConverges.tendsto_at
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f) (x : ℝ) :
    Tendsto (fun n : ℕ => fs n x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := |x| + 1
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [abs_nonneg x]
  have hxR : x ∈ Set.Icc (-R) R := by
    have hxabs : |x| ≤ R := by
      dsimp [R]
      nlinarith [abs_nonneg x]
    exact abs_le.mp hxabs
  rcases (eventually_atTop.1 (h R hR ε hε)) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  simpa [Real.dist_eq] using hN n hn x hxR
theorem LocallyUniformConverges.unique
    {fs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges fs g) :
    f = g := by
  funext x
  exact tendsto_nhds_unique (hf.tendsto_at x) (hg.tendsto_at x)
/-- Sequential continuity of a wave map in the local-uniform topology, restricted
to a trapping set. -/
def LocalUniformContinuousOn
    (trap : (ℝ → ℝ) → Prop) (Tmap : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (seq : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
    (∀ n, trap (seq n)) →
      trap u →
        LocallyUniformConverges seq u →
          LocallyUniformConverges (fun n => Tmap (seq n)) (Tmap u)
theorem LocalUniformContinuousOn.fixed_of_common_limit
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hcont : LocalUniformContinuousOn trap Tmap)
    {seq : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hseq : ∀ n, trap (seq n)) (hu : trap u)
    (hconv : LocallyUniformConverges seq u)
    (himage : LocallyUniformConverges (fun n => Tmap (seq n)) u) :
    Tmap u = u := by
  have hT :
      LocallyUniformConverges (fun n => Tmap (seq n)) (Tmap u) :=
    hcont seq u hseq hu hconv
  exact hT.unique himage
/-- A sequence is locally-uniformly asymptotically fixed by `Tmap`. -/
def LocallyUniformApproxFixed
    (Tmap : (ℝ → ℝ) → ℝ → ℝ) (seq : ℕ → ℝ → ℝ) : Prop :=
  ∀ R > 0, ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ x : ℝ, x ∈ Set.Icc (-R) R →
      |Tmap (seq n) x - seq n x| < ε
/-- Sequential compactness of the range of a wave map in the local-uniform
topology, restricted to a trapping set. -/
def LocalUniformSequentiallyCompactRange
    (trap : (ℝ → ℝ) → Prop) (Tmap : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ seq : ℕ → ℝ → ℝ,
    (∀ n, trap (seq n)) →
      ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        ∃ U : ℝ → ℝ,
          trap U ∧
            LocallyUniformConverges (fun n => Tmap (seq (subseq n))) U
theorem LocalUniformSequentiallyCompactRange.exists_fixed_of_approx_fixed
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hcompact : LocalUniformSequentiallyCompactRange trap Tmap)
    (hcont : LocalUniformContinuousOn trap Tmap)
    {seq : ℕ → ℝ → ℝ}
    (hseq : ∀ n, trap (seq n))
    (happrox : LocallyUniformApproxFixed Tmap seq) :
    ∃ U : ℝ → ℝ, trap U ∧ Tmap U = U := by
  rcases hcompact seq hseq with ⟨subseq, hsubseq, U, hU, hconv_image⟩
  have hconv_seq :
      LocallyUniformConverges (fun n => seq (subseq n)) U := by
    intro R hR ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have happrox_sub :
        ∀ᶠ n in atTop, ∀ x : ℝ, x ∈ Set.Icc (-R) R →
          |Tmap (seq (subseq n)) x - seq (subseq n) x| < ε / 2 :=
      hsubseq.tendsto_atTop.eventually (happrox R hR (ε / 2) hε2)
    filter_upwards [hconv_image R hR (ε / 2) hε2, happrox_sub] with n himg happ
    intro x hx
    have hsplit :
        seq (subseq n) x - U x =
          (seq (subseq n) x - Tmap (seq (subseq n)) x) +
            (Tmap (seq (subseq n)) x - U x) := by
      ring_nf
    have hleft :
        |seq (subseq n) x - Tmap (seq (subseq n)) x| < ε / 2 := by
      simpa [abs_sub_comm] using happ x hx
    have hsum :
        |seq (subseq n) x - U x| <
          ε / 2 + ε / 2 := by
      rw [hsplit]
      exact lt_of_le_of_lt (abs_add_le _ _)
        (add_lt_add hleft (himg x hx))
    simpa using hsum
  exact
    ⟨U, hU,
      hcont.fixed_of_common_limit
        (seq := fun n => seq (subseq n)) (u := U)
        (fun n => hseq (subseq n)) hU hconv_seq hconv_image⟩
end
end Chemotaxis.Paper1
end


