-- Prove2me | Definitions.hex_50.hex_71.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence
-- name    : Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:28:55.913865+00:00
-- url     : https://prove2.me/theorems/5071dbca-7b9d-5abc-a79b-b5b20be5f725
-- title:
--   Corrected strong logistic boundedness and maximal continuation on the unit interval
-- statement:
--   Let $N$ be a positive integer parameter, let $\alpha,\gamma,m,\mu,\nu,a,b,\chi_0>0$, and let $\beta\ge 0$. On the spatial domain $[0,1]$, consider the parabolic–elliptic chemotaxis system
--
--   $$
--   \begin{aligned}
--    u_t &= u_{xx}-\chi_0\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--    0 &= v_{xx}-\mu v+\nu u^\gamma,
--    \qquad 0<x<1,\quad 0<t<T,\\
--    u_x(t,0)&=u_x(t,1)=v_x(t,0)=v_x(t,1)=0,
--    \qquad 0<t<T.
--   \end{aligned}
--   $$
--
--   The endpoint derivatives are taken from within the interval. A classical solution on a finite horizon $T>0$ satisfies $u>0$ and $v\ge 0$ on $(0,T)\times[0,1]$. Both functions are spatially $C^2$ on $(0,1)$ at each positive time before $T$ and are $C^1$ in time at each point of $[0,1]$, with $u_t$ jointly continuous on the open space–time cylinder. The initial datum $u_0$ is bounded and continuous on $[0,1]$ and has a uniform positive lower bound there. The initial trace means $\|u(t,\cdot)-u_0\|_{L^\infty([0,1])}\to 0$ as $t\downarrow 0$, where the norm denotes the pointwise supremum of the absolute value over the closed interval.
--
--   Write $A=\max\{N\alpha-2,0\}$ and $q_*=\max\{1,N\alpha/2\}$. Let $K$ be the right-hand lower limit of the unit-interval critical profile as its exponent tends to $q_*$ from above. Set $\Psi(s)=(s/(1+s))^{1+s}$ and $\Theta(s)=s^s(1+s)^{-(1+s)}$. The corrected strong logistic hypothesis requires at least one of the following four alternatives.
--
--   $$
--   \begin{array}{ll}
--   \mathrm{(i)} & \beta\ge0,\quad \alpha>m+\gamma-1,\\[3pt]
--   \mathrm{(ii)} & \beta\ge\tfrac12,\quad \alpha>2m+\gamma-2,\\[3pt]
--   \mathrm{(iii)} & \beta\ge0,\quad \alpha=m+\gamma-1,\quad
--    \left[A=0\ \text{or}\ \chi_0<\dfrac{(A+2m)b}{A(\nu+\Psi(\beta)K)}\right],\\[6pt]
--   \mathrm{(iv)} & \beta\ge\tfrac12,\quad \alpha=2m+\gamma-2,\quad q_*>2-2m,\quad
--    \left[A=0\ \text{or}\ \chi_0<\sqrt{\dfrac{8b}{A\Theta(2\beta-1)K}}\right].
--   \end{array}
--   $$
--
--   Under this hypothesis, for every such $u_0$ there exist $T>0$ and a classical solution $(u,v)$ with initial trace $u_0$ for which a constant $M$ satisfies $\|u(t,\cdot)\|_{L^\infty([0,1])}\le M$ for all $0<t<T$. Moreover, for every finite horizon and every classical solution with that trace, there is such a bound throughout its positive time interval. If $m\ge1$, then for every such $u_0$ at least one maximal continuation exists and every maximal continuation is global and eventually uniformly bounded in $u$. Globality means that the same pair is a classical solution on every finite horizon. Eventual boundedness means that there exist $M$ and $t_0>0$ such that $\|u(t,\cdot)\|_{L^\infty([0,1])}\le M$ for all $t\ge t_0$. A finite maximal continuation would have a positive terminal time $T_{\max}$ and would satisfy at least one of two alternatives. Either every real upper threshold is exceeded by $u$ at some point of $(0,T_{\max})\times(0,1)$ or $u$ falls strictly below every positive threshold at some point of that cylinder. When $m\ge1$, the first alternative is required.
--
--   The corrected statement adds the strict exponent restriction $q_*>2-2m$ to the fourth alternative of the printed criterion. It separates local existence and bounds on every finite classical branch from the maximal-continuation conclusion, which is restricted to $m\ge1$ and gives eventual uniform boundedness on each global branch.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Theorem 1.3, PDF p. 8.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean, lines 32-55, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_59.hex_1c.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedBoundedness
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
/-- The corrected one-dimensional content of Paper 2, Theorem 1.3.

The first conjunct records genuine local inhabitation and the a-priori bound
for every finite classical branch.  The second conjunct is the faithful
maximal-continuation conclusion in the paper's `m >= 1` global regime. -/
def CorrectedTheorem_1_3_OneDimensional (p : CM2Params) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.χ₀ →
    CorrectedStrongLogisticCondition p →
      ((∀ u₀ : intervalDomainPoint → ℝ,
          PaperPositiveInitialDatum intervalDomainM u₀ →
            (∃ T > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
              IsPaper2ClassicalSolution intervalDomainM p T u v ∧
                InitialTrace intervalDomainM u₀ u ∧
                IsPaper2BoundedBefore intervalDomainM T u) ∧
            (∀ T, ∀ u v : ℝ → intervalDomainPoint → ℝ,
              IsPaper2ClassicalSolution intervalDomainM p T u v →
                InitialTrace intervalDomainM u₀ u →
                  IsPaper2BoundedBefore intervalDomainM T u)) ∧
       (1 ≤ p.m →
          ∀ u₀ : intervalDomainPoint → ℝ,
            PaperPositiveInitialDatum intervalDomainM u₀ →
              Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
              ∀ branch : Paper2MaximalContinuation intervalDomainM p u₀,
                branch.IsGlobal ∧ branch.IsBounded))
end Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds
end
end


