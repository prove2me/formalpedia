-- Prove2me | Definitions.hex_40.hex_5c.Def_TCS500_Check_0724
-- name    : TCS500_Check_0724
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:34.196549+00:00
-- url     : https://prove2.me/theorems/405c5750-43eb-5cc3-958d-93a1e6d1415b
-- title:
--   TCS-0724 · Limited-memory convex optimization
-- statement:
--   Determine, up to universal constant factors, the deterministic first-order oracle complexity $T(d,M,\varepsilon)$ of minimizing a globally convex, Euclidean $1$-Lipschitz function with a global minimizer in the unit ball, when only $M$ bits can be retained between queries. The target is the entire tradeoff for integers $d\geq1$, $M\geq0$ and real $0<\varepsilon\leq1/4$, including the parameters for which $T(d,M,\varepsilon)=\infty$.
--
--   ### Definitions and conventions
--
--   Let $\mathcal F_d$ contain all convex functions $f:\mathbb R^d\to\mathbb R$ such that $|f(x)-f(y)|\leq\|x-y\|_2$ for every $x,y$, and such that some global minimizer $x_*$ satisfies $\|x_*\|_2\leq1$. A subgradient at $x$ is a vector $g$ with $f(y)\geq f(x)+\langle g,y-x\rangle$ for every $y\in\mathbb R^d$. A query at any $x\in\mathbb R^d$ returns the exact pair $(f(x),g)$ for any valid subgradient; correctness is required for every sequence of such choices. An $M$-bit, $t$-query algorithm consists of deterministic maps $\phi_i:\{0,1\}^M\to\mathbb R^d$, $\psi_i:\{0,1\}^M\times\mathbb R\times\mathbb R^d\to\{0,1\}^M$ for $1\leq i\leq t$, and $\zeta:\{0,1\}^M\to\mathbb R^d$. Starting with $s_0=0^M$, it queries $x_i=\phi_i(s_{i-1})$, receives $(f(x_i),g_i)$, and sets $s_i=\psi_i(s_{i-1},f(x_i),g_i)$. Its final output is $\zeta(s_t)$; for $t=0$ it is $\zeta(s_0)$. All maps may depend on $d,M,t,\varepsilon$, but not on the unknown function. They are unrestricted mathematical maps: computing an update can use arbitrary real operations and temporary memory. Only the retained state is limited; there is no runtime, uniformity or computability requirement on these maps. The iteration index is implicit in the maps and is not charged to memory. Define $R(d,M,t)=\inf_A\sup_{f\in\mathcal F_d,\,(g_i)}[f(\zeta(s_t))-\min_x f(x)]$, and $T(d,M,\varepsilon)=\min\{t\in\mathbb N_0:R(d,M,t)\leq\varepsilon\}$, with the minimum of the empty set equal to infinity. The infimum over algorithms need not be attained: $R\leq\varepsilon$ means that for every $\eta>0$ some algorithm has worst-case error at most $\varepsilon+\eta$. Queries and outputs are not restricted to the unit ball.
--
--   Shared definitions for this card include [How to read the shared definitions](https://vaclavrozhon.github.io/atlas/definitions.html#conventions).
--
--   ### Answer criterion
--
--   Supply a noncircular characterization $G(d,M,\varepsilon)\in[0,\infty]$ and a complete Lean-checked proof of $cG\leq T\leq CG$ throughout the stated domain, for fixed $c,C>0$. Prove exactly which parameters have infinite complexity. The memory argument and requested accuracy must be those stated, without an unstated constant enlargement of memory or accuracy. Upper bounds must respect the infimum convention. Resolving only optimal-query memory requirements or one accuracy regime is not a characterization of the full tradeoff.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `guess : ℕ → ℕ → ℝ → ENNReal`. Import `Definitions.Def_TCS500_Check_0724` and use `TCS500_Check_0724 guess` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-0724, Limited-memory convex optimization. https://vaclavrozhon.github.io/atlas/index.html#TCS-0724
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Oracles.lean
--   Reference: Open Problem: The Oracle Complexity of Convex Optimization with Limited Memory Sections 2–4, especially Equation (4) and Question 1; Appendices A–C. https://proceedings.mlr.press/v99/woodworth19a.html

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical

def TCS500_Check_0724 (guess : ℕ → ℕ → ℝ → ENNReal) : Prop :=
  Atlas500.B.tcs0724 guess


