-- Prove2me | Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
-- name    : Chemotaxis_Paper2_GlobalExistenceCriteria
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:30.518386+00:00
-- url     : https://prove2.me/theorems/8d696791-88ec-5156-bac4-e7154c67d42d
-- title:
--   Classical solution class, boundedness notions and criteria for global existence in a chemotaxis system with logistic source
-- statement:
--   Throughout, $\Omega$ is a bounded domain with closure $\overline\Omega$ and boundary $\partial\Omega$, presented abstractly through its interior, its boundary, its volume $|\Omega|$, the supremum norm $\|\cdot\|_\infty$ and the integral over $\Omega$, the gradient magnitude $|\nabla\cdot|$, the time derivative, the Laplacian, the normal derivative $\partial_{\mathbf n}$, the chemotactic divergence operator, the cross-diffusion energy term, a prescribed notion of admissible initial datum and a prescribed notion of classical regularity. Integrals without a domain are over $\Omega$. The system has the parameters $N\in\mathbb N$ (a positive integer dimension parameter), $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$ and $\chi_0\in\mathbb R$. Put
--   $$
--   \Theta(s)=s^s(1+s)^{-(1+s)},\qquad \Psi(s)=\Bigl(\frac{s}{1+s}\Bigr)^{1+s}.
--   $$
--
--   Definitions of the solution class.
--
--   The positive part of a real number is $r_+=\max\{r,0\}$. A classical solution on $(0,T)$ is a pair $(u,v)$ for which $T>0$, the pair has the prescribed classical regularity on $(0,T)$, and for all $0<t<T$ one has $u(t,x)>0$ and $v(t,x)\ge0$ at every point $x\in\overline\Omega$, the two equations
--   $$
--   \partial_t u=\Delta u-\chi_0\,\nabla\!\cdot J(u,v)+u\,(a-b\,u^{\alpha}),\qquad 0=\Delta v-\mu v+\nu u^{\gamma}
--   $$
--   hold at every $x\in\Omega$, and $\partial_{\mathbf n}u=\partial_{\mathbf n}v=0$ at every $x\in\partial\Omega$. Here $J(u,v)$ is the prescribed chemotactic flux, whose divergence is the chemotactic divergence operator of the domain, depending on $m$ and $\beta$. A global classical solution is a pair that is a classical solution on $(0,T)$ for every $T>0$.
--
--   An initial trace of $u$ equal to $u_0$ means
--   $$
--   \forall\varepsilon>0\ \exists\delta>0\ \forall t\in(0,\delta)\qquad \|u(t,\cdot)-u_0\|_\infty<\varepsilon .
--   $$
--   A positive initial datum is an admissible $u_0$ with $u_0(x)>0$ for every $x\in\Omega$. A uniformly positive initial datum is an admissible $u_0$ for which there is $\eta>0$ with $u_0(x)\ge\eta$ for every $x\in\overline\Omega$.
--
--   Definitions of boundedness and integral conditions.
--
--   Eventual boundedness of $u$ means that there is $M$ such that $\|u(t,\cdot)\|_\infty\le M$ for all sufficiently large $t$. Boundedness before $T_{\max}$ means that there is one $M$ with $\|u(t,\cdot)\|_\infty\le M$ for all $0<t<T_{\max}$. The power-integral bound before $T_{\max}$ at exponent $p$ means that there is $C$ with $\int u(t,x)^p\,dx\le C$ for all $0<t<T_{\max}$. For an initial profile $u_0$, mass conservation before $T_{\max}$ means $\int u(t,x)\,dx=\int u_0(x)\,dx$ for all $0<t<T_{\max}$, and the logistic mass bound before $T_{\max}$ means
--   $$
--   \int u(t,x)\,dx\le\max\Bigl\{\int u_0(x)\,dx,\ (a/b)^{1/\alpha}\,|\Omega|\Bigr\}\qquad\text{for all }0<t<T_{\max}.
--   $$
--   Supremum-norm monotonicity on a set $I$ of times means $\|u(t_2,\cdot)\|_\infty\le\|u(t_1,\cdot)\|_\infty$ whenever $t_1,t_2\in I$ and $t_1\le t_2$.
--
--   Definitions of estimates, each required for all $0<t<T$ and with the stated constants fixed.
--
--   The weighted gradient estimate at exponent $p$ with constant $M_*$ asks for both
--   $$
--   \int\frac{|\nabla v|^{2p}}{v^{p}}\le M_*\int u^{\gamma p},\qquad
--   \int\frac{|\nabla v|^{2p}}{(1+v)^{(1+\beta)p}}\le\Theta(\beta)^{p}\,M_*\int u^{\gamma p}.
--   $$
--   The weighted signal estimate at exponent $p$ with constants $\varepsilon,C_\varepsilon$ asks for
--   $$
--   \int\frac{v^{p+1}}{(1+v)^{\beta}}\le\varepsilon\int\frac{u^{\gamma(p+1)}}{(1+v)^{\beta}}+C_\varepsilon\Bigl(\int\frac{v}{(1+v)^{\beta/(p+1)}}\Bigr)^{p+1}.
--   $$
--   The mass-gradient interpolation estimate at exponent $p$ with constants $\varepsilon,C_\varepsilon$ asks for
--   $$
--   \int u^{p}\le\varepsilon\int u^{p-2}|\nabla u|^{2}+C_\varepsilon\Bigl(\int u\Bigr)^{p}.
--   $$
--   The cross-diffusion bootstrap estimate with exponent $\rho$ asks that for every $\varepsilon>0$ and every $p>1$ there is a real $C_\varepsilon$ such that the cross-diffusion energy term of the system at exponent $p$ is at most $\varepsilon\int u^{p-2}|\nabla u|^2+C_\varepsilon\int u^{p+\rho}$. The energy bootstrap inequality with exponents $\rho,p_0$ asks that for every $p\ge p_0$ there are $A,B,K>0$ and a real $L$ with
--   $$
--   \frac1p\frac{d}{dt}\int u^{p}+A\int\bigl|\nabla\bigl(u^{p/2}\bigr)\bigr|^{2}+B\int u^{p}\le K\int u^{p+\rho}+L .
--   $$
--
--   Definitions of maximal continuation.
--
--   The finite-horizon alternative on $(0,T_{\max})$ is the statement
--   $$
--   \bigl(\forall M\ \exists t\in(0,T_{\max})\ \exists x\in\Omega:\ M<u(t,x)\bigr)\ \lor\ \bigl(\forall\delta>0\ \exists t\in(0,T_{\max})\ \exists x\in\Omega:\ u(t,x)<\delta\bigr),
--   $$
--   and its upper-blow-up form keeps only the first disjunct. A maximal continuation from an initial profile $u_0$ is one of two kinds of data. A finite branch consists of $T_{\max}>0$ and a classical solution $(u,v)$ on $(0,T_{\max})$ with initial trace $u_0$ satisfying the finite-horizon alternative, and in case $m\ge1$ satisfying the upper-blow-up form. A global branch consists of a global classical solution with initial trace $u_0$. A branch is global when it is of the second kind. A branch is bounded when $u$ is bounded before $T_{\max}$ on a finite branch and eventually bounded on a global branch.
--
--   Definitions of the data and hypotheses used in the statements.
--
--   The sensitivity threshold is
--   $$
--   \chi_\beta=\frac{2(2\beta-1)}{\max\{2,\gamma N\}} .
--   $$
--   Semigroup estimate data consist of an $L^q$ norm for scalar profiles, a vector $L^q$ norm, a fractional norm $\|\cdot\|_{\sigma,q}$, a semigroup $S(t)$, an operator family for its action on divergence terms, and an embedding norm. A constants package consists of a real $K\ge0$. The strong logistic condition, for a constants package with constant $K$, is the disjunction of the four cases below, where $\kappa=(N\alpha-2)_+$.
--
--   (i) $\beta\ge0$ and $\alpha>m+\gamma-1$.
--
--   (ii) $\beta\ge\tfrac12$ and $\alpha>2m+\gamma-2$.
--
--   (iii) $\beta\ge0$, $\alpha=m+\gamma-1$, and either $\kappa=0$ or $\chi_0<\dfrac{(\kappa+2m)\,b}{\kappa\,(\nu+\Psi(\beta)K)}$.
--
--   (iv) $\beta\ge\tfrac12$, $\alpha=2m+\gamma-2$, and either $\kappa=0$ or $\chi_0<\sqrt{\dfrac{8b}{\kappa\,\Theta(2\beta-1)\,K}}$.
--
--   Auxiliary facts that are stated and recorded as lemmas.
--
--   Elementary facts about the positive part are $r_+\ge0$, $r_+\ge r$, $r_+=r$ for $r\ge0$, $r_+=0$ for $r\le0$, and $r_+=0$ if and only if $r\le0$. A classical solution on $(0,T)$ is characterized by its components, that is by $T>0$, the regularity, positivity of $u$, nonnegativity of $v$, the two equations and the Neumann conditions, and each component can be recovered from a classical solution, in particular $T>0$, the regularity, $u(t,x)>0$ and $v(t,x)\ge0$ at every point of the closed domain for $0<t<T$, the two equations at interior points and the two Neumann conditions at boundary points. An initial trace gives, for each $\varepsilon>0$, a $\delta>0$ as in its definition. A positive initial datum is admissible and positive at interior points, and a uniformly positive initial datum is admissible and has a positive uniform lower bound.
--
--   Statements, which are conditional assertions stated in the bundle and not asserted to hold.
--
--   The smoothing and increment statement for semigroup data $S$ reads as follows. For all $\sigma\ge0$, $q\ge1$ and $0<\delta<\mu$ there is $C>0$ such that for all $t>0$ and all scalar profiles $f$,
--   $$
--   \|S(t)f\|_{\sigma,q}\le C\,t^{-\sigma}e^{-\delta t}\,\|f\|_{L^q},
--   $$
--   and for every $0<\sigma\le1$ there is $C>0$ such that for all $t>0$ and all $f$,
--   $$
--   \|S(t)f-f\|_{L^2}\le C\,t^{\sigma}\,\|f\|_{\sigma,2}.
--   $$
--
--   The bootstrap hypothesis for $u$ with parameters $N,T,\rho,p_0$ is the conjunction of $\rho>0$, $T>0$, $p_0>\max\{1,\rho N/2\}$ and the power-integral bound at exponent $p_0$ before $T$. The energy bootstrap statement says that for every $N>0$, every $u$ and all $T,\rho,p_0$, the bootstrap hypothesis together with the energy bootstrap inequality with exponents $\rho,p_0$ implies the power-integral bound before $T$ at every exponent $p>1$. The cross-diffusion bootstrap statement says that for every $T>0$ and every classical solution $(u,v)$ on $(0,T)$, if for some $\rho>0$ the cross-diffusion bootstrap estimate with exponent $\rho$ holds and there is $p_0>\max\{1,\rho N/2\}$ with the power-integral bound before $T$ at exponent $p_0$, then the power-integral bound before $T$ holds at every exponent $p>1$.
--
--   For every $T>0$ and every classical solution $(u,v)$ on $(0,T)$ the following are stated. For every $p\ge1$ and every $0<t<T$ one has $\|v(t,\cdot)\|_{L^p}\le(\nu/\mu)\,\|u(t,\cdot)^\gamma\|_{L^p}$. For every $p>1$ there is $M_*>0$ such that the weighted gradient estimate holds at exponent $p$ with constant $M_*$ on $(0,T)$. For every $p>\max\{1,\beta\}$ and every $\varepsilon>0$ there is $C_\varepsilon>0$ such that the weighted signal estimate holds on $(0,T)$.
--
--   For a positive initial datum $u_0$, every $T>0$ and every classical solution $(u,v)$ on $(0,T)$ with initial trace $u_0$, the mass statement says that $a=b=0$ implies mass conservation before $T$ and $a>0$, $b>0$ implies the logistic mass bound before $T$. The mass derivative identity says that for every classical solution on $(0,T)$ and every $0<t<T$ the map $\tau\mapsto\int u(\tau,x)\,dx$ is differentiable at $t$ with derivative $\int u(t,x)\,(a-b\,u(t,x)^\alpha)\,dx$. The mass comparison statement says that the conclusion of the mass statement holds for every such solution whenever this derivative formula is available on $(0,T)$.
--
--   For a positive initial datum, every $T_{\max}>0$ and every classical solution on $(0,T_{\max})$ with initial trace $u_0$, the supremum statement says that if $p>\max\{N,mN,\gamma N\}$ and the power-integral bound at exponent $p$ holds before $T_{\max}$, then $u$ is bounded before $T_{\max}$. The differential-inequality statement says that for every $u$ and all $T>0$, $p>1$, constants $C_1,C_2,C_3\ge0$, $C_4>0$ and numbers $0<\varepsilon\le\kappa_0$, if for all $0<t<T$
--   $$
--   \frac{d}{dt}\int u^{p}+C_3\int u^{p+\kappa_0-\varepsilon}\le C_1+C_2\int u^{p}-C_4\int u^{p+\kappa_0},
--   $$
--   then the power-integral bound at exponent $p$ holds before $T$. The monotonicity statement says that if $\chi_0\le0$ then the following hold for every $T>0$ and every classical solution on $(0,T)$. For $a>0$ and $b>0$, if $t_0\in(0,T)$ and $(a/b)^{1/\alpha}<\|u(t_0,\cdot)\|_\infty$ then the supremum norm is nonincreasing on $(0,t_0]$. For $a=b=0$ the supremum norm is nonincreasing on $(0,T)$. The interpolation statement says that for a positive initial datum, every $T>0$ and every classical solution on $(0,T)$ with initial trace $u_0$, for every $\varepsilon>0$ and $p>1$ there is $C_\varepsilon>0$ such that the mass-gradient interpolation estimate holds on $(0,T)$.
--
--   The three boundedness statements are as follows. The statement for nonpositive sensitivity assumes $\chi_0\le0$ and says the following for every uniformly positive initial datum $u_0$. If $a>0$ and $b>0$, there are $T_{\max}>0$ and a classical solution on $(0,T_{\max})$ with initial trace $u_0$ and $\|u(t,\cdot)\|_\infty\le\max\{\|u_0\|_\infty,(a/b)^{1/\alpha}\}$ for $0<t<T_{\max}$, and if $m\ge1$ the pair is a global classical solution. If $a=b=0$, the same holds with the bound $\|u(t,\cdot)\|_\infty\le\|u_0\|_\infty$. The statement for weak cross-diffusion assumes $a,b\ge0$ and $\beta\ge1$. For $0<m<1$ it asserts, for every uniformly positive initial datum, a classical solution on some $(0,T_{\max})$ with initial trace $u_0$ and bounded before $T_{\max}$. For $m=1$ and $\chi_0<\chi_\beta$ it asserts a global classical solution with initial trace $u_0$ that is eventually bounded. The statement under a strong logistic source assumes $a>0$, $b>0$, $m>0$ and the strong logistic condition. It asserts, for every uniformly positive initial datum, a classical solution on some $(0,T_{\max})$ with initial trace $u_0$ that is bounded before $T_{\max}$, and for $m\ge1$ a global classical solution with initial trace $u_0$ that is eventually bounded. An amended form of the weak cross-diffusion statement assumes $a=0$ or $b>0$ and $\beta\ge1$. For $0<m<1$ it asserts that every uniformly positive initial datum has a maximal continuation and that every maximal continuation is bounded. For $m=1$ and $\chi_0<\chi_\beta$ it asserts that a maximal continuation exists and that every maximal continuation is global and bounded.
--
--   This bundle fixes the vocabulary for boundedness and global existence of the positive chemotaxis system with logistic source. It specifies the solution class, the initial trace, the two classes of initial data, the boundedness notions, the integral and weighted estimates, the maximal continuations with their finite-horizon alternative, and the four parameter regimes whose boundedness and global existence are asserted. The statements about estimates, the semigroup, the mass, the supremum norm and the three boundedness assertions are stated here as propositions and are not asserted to hold by this bundle. Only the positive-part facts and the elementary recoveries from the definitions are recorded as lemmas.
--
--   See also CRS-I Thm 1.2 (E3).
-- source:
--   Chemotaxis/Paper2/GlobalExistenceCriteria.lean, lines 27-1419, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c0.hex_51.Def_Chemotaxis_Paper2_BoundedDomainDefinitions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
def positivePart (r : ℝ) : ℝ := max r 0
lemma positivePart_nonneg (r : ℝ) : 0 ≤ positivePart r := by
  exact le_max_right r 0
lemma le_positivePart (r : ℝ) : r ≤ positivePart r := by
  exact le_max_left r 0
lemma positivePart_eq_self_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    positivePart r = r := by
  simp [positivePart, hr]
lemma positivePart_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    positivePart r = 0 := by
  simp [positivePart, hr]
lemma positivePart_eq_zero_iff {r : ℝ} :
    positivePart r = 0 ↔ r ≤ 0 := by
  constructor
  · intro h
    have hr : r ≤ positivePart r := le_positivePart r
    linarith
  · exact positivePart_eq_zero_of_nonpos
def IsPaper2ClassicalSolution
    (D : BoundedDomainData) (p : CM2Params) (T : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  0 < T ∧
    D.classicalRegularity T u v ∧
    -- **Positivity (closed domain).**  A paper solution is a POSITIVE classical
    -- solution (Chen–Ruau–Shen study positive classical solutions of (CM)
    -- throughout); under homogeneous Neumann BC the strong maximum principle
    -- forces `u > 0` up to the CLOSED boundary, not merely on the open interior.
    -- This closed-domain positivity is exactly what gives the elliptic source
    -- `ν·u^γ` a positive lower bound on the compact `[0,1]`, hence `C²`-Neumann
    -- regularity (cf. `SourceCoeffQuadraticDecay`).  Constant build-path
    -- constructors discharge it with a positive constant `c > 0`.
    (∀ t x, 0 < t → t < T → 0 < u t x) ∧
    -- **Nonnegativity of the chemical concentration (closed domain).**  A paper
    -- solution is a POSITIVE classical solution: alongside `u > 0`, the chemical
    -- concentration `v` is nonnegative (Chen–Ruau–Shen).  Unlike `u`, the
    -- concentration may vanish, so the faithful statement is `0 ≤ v` (not strict).
    -- This is exactly what the chemotactic flux quotient `(1+v)^{-β}` needs: it
    -- keeps `1 + v ≥ 1 > 0` on the compact `[0,1]`.  Build-path constructors set
    -- `v` to `0` or a positive constant, discharging `0 ≤ v` trivially.
    (∀ t x, 0 < t → t < T → 0 ≤ v t x) ∧
    (∀ t x, 0 < t → t < T → x ∈ D.inside →
      D.timeDeriv u t x =
        D.laplacian (u t) x
          - p.χ₀ * D.chemotaxisDiv p (u t) (v t) x
          + u t x * (p.a - p.b * (u t x) ^ p.α)) ∧
    (∀ t x, 0 < t → t < T → x ∈ D.inside →
      0 = D.laplacian (v t) x - p.μ * v t x + p.ν * (u t x) ^ p.γ) ∧
    (∀ t x, 0 < t → t < T → x ∈ D.boundary →
      D.normalDeriv (u t) x = 0 ∧ D.normalDeriv (v t) x = 0)
def IsPaper2GlobalClassicalSolution
    (D : BoundedDomainData) (p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ T > 0, IsPaper2ClassicalSolution D p T u v
lemma IsPaper2ClassicalSolution.of_components
    {D : BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (hT : 0 < T)
    (hreg : D.classicalRegularity T u v)
    (hpos :
      ∀ t x, 0 < t → t < T → 0 < u t x)
    (hv_nonneg :
      ∀ t x, 0 < t → t < T → 0 ≤ v t x)
    (hpde_u :
      ∀ t x, 0 < t → t < T → x ∈ D.inside →
        D.timeDeriv u t x =
          D.laplacian (u t) x
            - p.χ₀ * D.chemotaxisDiv p (u t) (v t) x
            + u t x * (p.a - p.b * (u t x) ^ p.α))
    (hpde_v :
      ∀ t x, 0 < t → t < T → x ∈ D.inside →
        0 = D.laplacian (v t) x - p.μ * v t x + p.ν * (u t x) ^ p.γ)
    (hneumann :
      ∀ t x, 0 < t → t < T → x ∈ D.boundary →
        D.normalDeriv (u t) x = 0 ∧ D.normalDeriv (v t) x = 0) :
    IsPaper2ClassicalSolution D p T u v :=
  ⟨hT, hreg, hpos, hv_nonneg, hpde_u, hpde_v, hneumann⟩
lemma IsPaper2ClassicalSolution.T_pos
    {D : BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2ClassicalSolution D p T u v) :
    0 < T :=
  h.1
lemma IsPaper2ClassicalSolution.regularity
    {D : BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2ClassicalSolution D p T u v) :
    D.classicalRegularity T u v :=
  h.2.1
/-- Closed-domain positivity: `0 < u t x` at EVERY point `x` (including the
boundary), for any interior time.  This is the genuine paper content (positive
classical solution; strong maximum principle up to the Neumann boundary). -/
lemma IsPaper2ClassicalSolution.u_pos_prime
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 < u t x :=
  h.2.2.1 t x ht0 htT
/-- Closed-domain nonnegativity of the chemical concentration: `0 ≤ v t x` at
EVERY point `x` (including the boundary), for any interior time.  Genuine paper
content (positive classical solution: `u > 0`, `v ≥ 0`). -/
lemma IsPaper2ClassicalSolution.v_nonneg
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ v t x :=
  h.2.2.2.1 t x ht0 htT
lemma IsPaper2ClassicalSolution.pde_u
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ D.inside) :
    D.timeDeriv u t x =
      D.laplacian (u t) x
        - p.χ₀ * D.chemotaxisDiv p (u t) (v t) x
        + u t x * (p.a - p.b * (u t x) ^ p.α) :=
  h.2.2.2.2.1 t x ht0 htT hx
lemma IsPaper2ClassicalSolution.pde_v
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ D.inside) :
    0 = D.laplacian (v t) x - p.μ * v t x + p.ν * (u t x) ^ p.γ :=
  h.2.2.2.2.2.1 t x ht0 htT hx
lemma IsPaper2ClassicalSolution.neumann
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ D.boundary) :
    D.normalDeriv (u t) x = 0 ∧ D.normalDeriv (v t) x = 0 :=
  h.2.2.2.2.2.2 t x ht0 htT hx
def InitialTrace
    (D : BoundedDomainData) (u₀ : D.Point → ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ →
    D.supNorm (fun x => u t x - u₀ x) < ε
lemma InitialTrace.eventually_small
    {D : BoundedDomainData} {u₀ : D.Point → ℝ} {u : ℝ → D.Point → ℝ}
    (h : InitialTrace D u₀ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      D.supNorm (fun x => u t x - u₀ x) < ε :=
  h ε hε
def PositiveInitialDatum (D : BoundedDomainData) (u₀ : D.Point → ℝ) : Prop :=
  D.initialAdmissible u₀ ∧ ∀ x, x ∈ D.inside → 0 < u₀ x
lemma PositiveInitialDatum.admissible
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1
lemma PositiveInitialDatum.pos
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PositiveInitialDatum D u₀) {x : D.Point} (hx : x ∈ D.inside) :
    0 < u₀ x :=
  h.2 x hx
/-- Paper-faithful positive initial datum (Shen Paper 2, Prop 1.1 / eq. (1.11)):
admissible data together with a *uniform* positive floor on the *closed* domain,
i.e. `inf_{x} u₀(x) > 0`.  This is strictly stronger than `PositiveInitialDatum`,
which only asks for positivity on the open interior `D.inside` and would wrongly
allow data like `x(1−x)` whose infimum is `0` (data the paper excludes). -/
def PaperPositiveInitialDatum (D : BoundedDomainData) (u₀ : D.Point → ℝ) : Prop :=
  D.initialAdmissible u₀ ∧ ∃ η : ℝ, 0 < η ∧ ∀ x : D.Point, η ≤ u₀ x
/-- The uniform floor witness: `∃ η > 0, ∀ x, η ≤ u₀ x`. -/
lemma PaperPositiveInitialDatum.floor
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : D.Point, η ≤ u₀ x :=
  h.2
def IsPaper2Bounded (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) : Prop :=
  ∃ M, ∀ᶠ t in atTop, D.supNorm (u t) ≤ M
def IsPaper2BoundedBefore
    (D : BoundedDomainData) (Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∃ M, ∀ t, 0 < t → t < Tmax → D.supNorm (u t) ≤ M
def LpPowerBoundedBefore
    (D : BoundedDomainData) (pExp Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∃ C, ∀ t, 0 < t → t < Tmax →
    D.integral (fun x => (u t x) ^ pExp) ≤ C
def MassConservedBefore
    (D : BoundedDomainData) (Tmax : ℝ)
    (u₀ : D.Point → ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < Tmax → D.integral (u t) = D.integral u₀
def LogisticMassUpperBoundBefore
    (D : BoundedDomainData) (p : CM2Params) (Tmax : ℝ)
    (u₀ : D.Point → ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < Tmax →
    D.integral (u t) ≤
      max (D.integral u₀) (((p.a / p.b) ^ (1 / p.α)) * D.volume)
def SupNormNonincreasingOn
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (I : Set ℝ) : Prop :=
  ∀ t₁, t₁ ∈ I → ∀ t₂, t₂ ∈ I → t₁ ≤ t₂ →
    D.supNorm (u t₂) ≤ D.supNorm (u t₁)
def WeightedGradientEstimate
    (D : BoundedDomainData) (pExp beta gamma Mstar T : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < T →
    D.integral
        (fun x => (D.gradNorm (v t) x) ^ (2 * pExp) / (v t x) ^ pExp) ≤
      Mstar * D.integral (fun x => (u t x) ^ (gamma * pExp)) ∧
    D.integral
        (fun x =>
          (D.gradNorm (v t) x) ^ (2 * pExp) /
            (1 + v t x) ^ ((1 + beta) * pExp)) ≤
      (Theta_beta beta) ^ pExp * Mstar *
        D.integral (fun x => (u t x) ^ (gamma * pExp))
def WeightedSignalEstimate
    (D : BoundedDomainData) (pExp beta gamma eps Ceps T : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < T →
    D.integral (fun x => (v t x) ^ (pExp + 1) / (1 + v t x) ^ beta) ≤
      eps *
          D.integral
            (fun x => (u t x) ^ (gamma * (pExp + 1)) / (1 + v t x) ^ beta) +
        Ceps *
          (D.integral
            (fun x => v t x / (1 + v t x) ^ (beta / (pExp + 1)))) ^ (pExp + 1)
def LpBootstrapEnergyInequality
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ)
    (T rho p0 : ℝ) : Prop :=
  ∀ pExp, p0 ≤ pExp →
    ∃ A > 0, ∃ B > 0, ∃ K > 0, ∃ L,
      ∀ t, 0 < t → t < T →
        (1 / pExp) *
            deriv (fun τ => D.integral (fun x => (u τ x) ^ pExp)) t +
          A *
            D.integral
              (fun x =>
                (D.gradNorm (fun y => (u t y) ^ (pExp / 2)) x) ^ 2) +
          B * D.integral (fun x => (u t x) ^ pExp) ≤
        K * D.integral (fun x => (u t x) ^ (pExp + rho)) + L
def CrossDiffusionBootstrapEstimate
    (D : BoundedDomainData) (p : CM2Params) (T rho : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ eps > 0, ∀ pExp > 1, ∃ Ceps,
    ∀ t, 0 < t → t < T →
      D.crossDiffusionEnergyTerm p pExp (u t) (v t) ≤
        eps *
            D.integral
              (fun x => (u t x) ^ (pExp - 2) * (D.gradNorm (u t) x) ^ 2) +
          Ceps * D.integral (fun x => (u t x) ^ (pExp + rho))
def LpMassGradientInterpolationEstimate
    (D : BoundedDomainData) (pExp eps Ceps T : ℝ)
    (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < T →
    D.integral (fun x => (u t x) ^ pExp) ≤
      eps *
          D.integral
            (fun x => (u t x) ^ (pExp - 2) * (D.gradNorm (u t) x) ^ 2) +
        Ceps * (D.integral (u t)) ^ pExp
def FiniteHorizonAlternative
    (D : BoundedDomainData) (Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  (∀ M, ∃ t x, 0 < t ∧ t < Tmax ∧ x ∈ D.inside ∧ M < u t x) ∨
    (∀ δ > 0, ∃ t x, 0 < t ∧ t < Tmax ∧ x ∈ D.inside ∧ u t x < δ)
def MGeOneFiniteHorizonAlternative
    (D : BoundedDomainData) (Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ M, ∃ t x, 0 < t ∧ t < Tmax ∧ x ∈ D.inside ∧ M < u t x
/-- A maximal-continuation branch for the Paper 2 system and one initial
datum.  In the finite branch, the extra `mge` field records Proposition 1.1's
sharper alternative when `m ≥ 1`: finite maximal time forces upper blow-up,
not merely loss of the positive lower floor. -/
inductive Paper2MaximalContinuation
    (D : BoundedDomainData) (p : CM2Params) (u₀ : D.Point → ℝ) : Type
  | finite
      (Tmax : ℝ) (u v : ℝ → D.Point → ℝ)
      (Tmax_pos : 0 < Tmax)
      (solution : IsPaper2ClassicalSolution D p Tmax u v)
      (initialTrace : InitialTrace D u₀ u)
      (alternative : FiniteHorizonAlternative D Tmax u)
      (mge : 1 ≤ p.m → MGeOneFiniteHorizonAlternative D Tmax u)
  | global
      (u v : ℝ → D.Point → ℝ)
      (solution : IsPaper2GlobalClassicalSolution D p u v)
      (initialTrace : InitialTrace D u₀ u)
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
namespace Paper2MaximalContinuation
/-- Whether a maximal-continuation carrier is on its global branch. -/
def IsGlobal
    {D : BoundedDomainData} {p : CM2Params} {u₀ : D.Point → ℝ} :
    Paper2MaximalContinuation D p u₀ → Prop
  | .finite .. => False
  | .global .. => True
/-- The paper's boundedness assertion on either maximal-continuation branch:
uniformly before the finite maximal horizon, or eventually uniformly on a
global trajectory. -/
def IsBounded
    {D : BoundedDomainData} {p : CM2Params} {u₀ : D.Point → ℝ} :
    Paper2MaximalContinuation D p u₀ → Prop
  | .finite Tmax u _v _hT _hsol _htrace _halt _hmge =>
      IsPaper2BoundedBefore D Tmax u
  | .global u _v _hsol _htrace => IsPaper2Bounded D u
end Paper2MaximalContinuation
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
def chiBeta (p : CM2Params) : ℝ :=
  2 * (2 * p.β - 1) / max 2 (p.γ * (p.N : ℝ))
/-- Paper-faithful amended Theorem 1.2.

The guard `a = 0 ∨ 0 < b` excludes exactly the false nonnegative-parameter
branch `0 < a ∧ b = 0`.  Unlike the legacy repository statement, the slow
branch is a statement about every branch of the maximal continuation, and it
also requires that such a branch exists.  In the critical `m = 1` case every
maximal branch is global and bounded. -/
def CorrectedTheorem_1_2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  (p.a = 0 ∨ 0 < p.b) → 1 ≤ p.β →
    ((0 < p.m → p.m < 1 →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        Nonempty (Paper2MaximalContinuation D p u₀) ∧
          ∀ branch : Paper2MaximalContinuation D p u₀,
            branch.IsBounded) ∧
    (p.m = 1 → p.χ₀ < chiBeta p →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        Nonempty (Paper2MaximalContinuation D p u₀) ∧
          ∀ branch : Paper2MaximalContinuation D p u₀,
            branch.IsGlobal ∧ branch.IsBounded))
structure SemigroupEstimateData (D : BoundedDomainData) where
  lpNorm : ℝ → (D.Point → ℝ) → ℝ
  vectorLpNorm : ℝ → (D.Point → ℝ) → ℝ
  fractionalNorm : ℝ → ℝ → (D.Point → ℝ) → ℝ
  semigroup : ℝ → (D.Point → ℝ) → D.Point → ℝ
  divergenceSemigroup : ℝ → (D.Point → ℝ) → D.Point → ℝ
  embeddingNorm : ℝ → ℝ → ℝ → (D.Point → ℝ) → ℝ
def Lemma_2_1 (D : BoundedDomainData) (p : CM2Params)
    (S : SemigroupEstimateData D) : Prop :=
  (∀ sigma q delta, 0 ≤ sigma → 1 ≤ q → 0 < delta → delta < p.μ →
    ∃ C > 0, ∀ t > 0, ∀ u : D.Point → ℝ,
      S.fractionalNorm sigma q (S.semigroup t u) ≤
        C * t ^ (-sigma) * Real.exp (-delta * t) * S.lpNorm q u) ∧
  (∀ sigma, 0 < sigma → sigma ≤ 1 →
    ∃ C > 0, ∀ t > 0, ∀ u : D.Point → ℝ,
      S.lpNorm 2 (fun x => S.semigroup t u x - u x) ≤
        C * t ^ sigma * S.fractionalNorm sigma 2 u)
def AbstractLpBootstrapHypothesis
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ)
    (N T rho p0 : ℝ) : Prop :=
  0 < rho ∧
    0 < T ∧
    max 1 (rho * N / 2) < p0 ∧
    LpPowerBoundedBefore D p0 T u
def Lemma_2_6 (D : BoundedDomainData) : Prop :=
  ∀ N > 0, ∀ u : ℝ → D.Point → ℝ, ∀ T rho p0,
    AbstractLpBootstrapHypothesis D u N T rho p0 →
      LpBootstrapEnergyInequality D u T rho p0 →
        ∀ pExp > 1, LpPowerBoundedBefore D pExp T u
def Corollary_2_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      (∃ rho > 0, CrossDiffusionBootstrapEstimate D p T rho u v ∧
        ∃ p0 > max 1 (rho * (p.N : ℝ) / 2),
          LpPowerBoundedBefore D p0 T u) →
      ∀ pExp > 1, LpPowerBoundedBefore D pExp T u
def Proposition_2_1
    (D : BoundedDomainData) (p : CM2Params)
    (S : SemigroupEstimateData D) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ pExp, 1 ≤ pExp →
        ∀ t, 0 < t → t < T →
          S.lpNorm pExp (v t) ≤
            (p.ν / p.μ) * S.lpNorm pExp (fun x => (u t x) ^ p.γ)
def Proposition_2_2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ pExp > 1, ∃ Mstar > 0,
        WeightedGradientEstimate D pExp p.β p.γ Mstar T u v
def Proposition_2_3 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ pExp, max 1 p.β < pExp →
        ∀ eps > 0, ∃ Ceps > 0,
          WeightedSignalEstimate D pExp p.β p.γ eps Ceps T u v
def Proposition_2_4 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
      IsPaper2ClassicalSolution D p T u v →
      InitialTrace D u₀ u →
        (p.a = 0 → p.b = 0 → MassConservedBefore D T u₀ u) ∧
          (0 < p.a → 0 < p.b → LogisticMassUpperBoundBefore D p T u₀ u)
/-- The no-flux mass-balance identity for Proposition 2.4.

This is the analytic step obtained by integrating the `u` equation over the
domain and killing the diffusion and chemotaxis-divergence boundary fluxes. -/
def Paper2MassDerivativeIdentity
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ t, 0 < t → t < T →
        HasDerivAt (fun τ => D.integral (u τ))
          (D.integral
            (fun x => u t x * (p.a - p.b * (u t x) ^ p.α))) t
/-- The ODE-comparison step for Proposition 2.4 once the exact mass derivative
identity has been proved.  It packages the initial trace at `t = 0`, the
constant-mass case `a = b = 0`, and the positive-logistic comparison bound. -/
def Paper2MassComparisonPrinciple
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
      IsPaper2ClassicalSolution D p T u v →
      InitialTrace D u₀ u →
      (∀ t, 0 < t → t < T →
        HasDerivAt (fun τ => D.integral (u τ))
          (D.integral
            (fun x => u t x * (p.a - p.b * (u t x) ^ p.α))) t) →
        (p.a = 0 → p.b = 0 → MassConservedBefore D T u₀ u) ∧
          (0 < p.a → 0 < p.b → LogisticMassUpperBoundBefore D p T u₀ u)
def Proposition_2_5 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    ∀ Tmax > 0, ∀ u v : ℝ → D.Point → ℝ,
      IsPaper2ClassicalSolution D p Tmax u v →
      InitialTrace D u₀ u →
        ∀ pExp,
          max (p.N : ℝ) (max (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))) < pExp →
            LpPowerBoundedBefore D pExp Tmax u →
              IsPaper2BoundedBefore D Tmax u
def Lemma_2_7 (D : BoundedDomainData) : Prop :=
  ∀ u : ℝ → D.Point → ℝ, ∀ T pExp C1 C2 C3 C4 eps alpha,
    0 < T → 1 < pExp →
      0 ≤ C1 → 0 ≤ C2 → 0 ≤ C3 → 0 < C4 →
        0 < eps → eps ≤ alpha →
          (∀ t, 0 < t → t < T →
            deriv (fun τ => D.integral (fun x => (u τ x) ^ pExp)) t +
                C3 * D.integral (fun x => (u t x) ^ (pExp + alpha - eps)) ≤
              C1 + C2 * D.integral (fun x => (u t x) ^ pExp) -
                C4 * D.integral (fun x => (u t x) ^ (pExp + alpha))) →
            LpPowerBoundedBefore D pExp T u
def Lemma_3_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  p.χ₀ ≤ 0 →
    (0 < p.a → 0 < p.b →
      ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
        IsPaper2ClassicalSolution D p T u v →
          ∀ t₀, 0 < t₀ → t₀ < T →
            (p.a / p.b) ^ (1 / p.α) < D.supNorm (u t₀) →
              SupNormNonincreasingOn D u (Set.Ioc (0 : ℝ) t₀)) ∧
    (p.a = 0 → p.b = 0 →
      ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
        IsPaper2ClassicalSolution D p T u v →
          SupNormNonincreasingOn D u (Set.Ioo (0 : ℝ) T))
def Lemma_4_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      InitialTrace D u₀ u →
        ∀ eps > 0, ∀ pExp > 1, ∃ Ceps > 0,
          LpMassGradientInterpolationEstimate D pExp eps Ceps T u
structure Paper2Constants (p : CM2Params) where
  K : ℝ
  K_nonneg : 0 ≤ K
def StrongLogisticCondition (p : CM2Params) (C : Paper2Constants p) : Prop :=
  (p.β ≥ 0 ∧ p.α > p.m + p.γ - 1) ∨
    (p.β ≥ 1 / 2 ∧ p.α > 2 * p.m + p.γ - 2) ∨
    (p.β ≥ 0 ∧ p.α = p.m + p.γ - 1 ∧
      (positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * C.K)))) ∨
    (p.β ≥ 1 / 2 ∧ p.α = 2 * p.m + p.γ - 2 ∧
      (positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          Real.sqrt
            (8 * p.b /
              (positivePart ((p.N : ℝ) * p.α - 2) *
                Theta_beta (2 * p.β - 1) * C.K))))
/-- Paper2 Theorem 1.1: boundedness/global existence for negative sensitivity. -/
def Theorem_1_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  p.χ₀ ≤ 0 →
    (0 < p.a → 0 < p.b →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2ClassicalSolution D p Tmax u v ∧
          InitialTrace D u₀ u ∧
          (∀ t, 0 < t → t < Tmax →
            D.supNorm (u t) ≤ max (D.supNorm u₀) ((p.a / p.b) ^ (1 / p.α))) ∧
          (1 ≤ p.m → IsPaper2GlobalClassicalSolution D p u v)) ∧
    (p.a = 0 → p.b = 0 →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2ClassicalSolution D p Tmax u v ∧
          InitialTrace D u₀ u ∧
          (∀ t, 0 < t → t < Tmax → D.supNorm (u t) ≤ D.supNorm u₀) ∧
          (1 ≤ p.m → IsPaper2GlobalClassicalSolution D p u v))
/-- Paper2 Theorem 1.2: boundedness/global existence for weak nonlinear cross diffusion. -/
def Theorem_1_2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 ≤ p.a → 0 ≤ p.b → 1 ≤ p.β →
    ((0 < p.m → p.m < 1 →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2ClassicalSolution D p Tmax u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2BoundedBefore D Tmax u) ∧
    (p.m = 1 → p.χ₀ < chiBeta p →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2Bounded D u))
/-- Paper2 Theorem 1.3: boundedness/global existence under a strong logistic source. -/
def Theorem_1_3 (D : BoundedDomainData) (p : CM2Params) (C : Paper2Constants p) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.m → StrongLogisticCondition p C →
    (∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
      ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2ClassicalSolution D p Tmax u v ∧
          InitialTrace D u₀ u ∧
          IsPaper2BoundedBefore D Tmax u) ∧
    (1 ≤ p.m →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2Bounded D u)
end
end Chemotaxis.Paper2
end


