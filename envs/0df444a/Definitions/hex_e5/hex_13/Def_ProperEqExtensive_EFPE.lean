-- Prove2me | Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE
-- name    : ProperEqExtensive_EFPE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:31.41126+00:00
-- url     : https://prove2.me/theorems/e513a8a6-4c2f-5e2a-ab3a-4195e33b31dc
-- title:
--   Extensive-form perfect equilibrium (agent-form trembles, sequence form)
-- statement:
--   **Extensive-form (trembling-hand) perfect equilibrium** (Selten 1975), written in the sequence form of §2.1.
--
--   Let $X$ be the sequence-form polytope of a tree-form decision problem, with sequences $\sigma$, decision points $j$, parent sequences $p_j$ and action sets $A_j$. For a fully mixed $x \in X$ and a utility vector $u$, the **local value** of a sequence $\sigma$ is the conditional expected utility of its subtree,
--   $$
--   W_x(\sigma) \;=\; \frac{1}{x[\sigma]} \sum_{\tau \preceq \sigma} u[\tau]\, x[\tau],
--   $$
--   where $\tau$ ranges over the sequences in the subtree below $\sigma$, including $\sigma$ itself.
--
--   1. $x$ is an **$\varepsilon$-perfect best response in the agent normal form** to $u$ if $x \in X$ is fully mixed and, for every decision point $j$ and actions $a, a' \in A_j$,
--   $$
--   W_x(ja) < W_x(ja') \;\Longrightarrow\; x[ja] \le \varepsilon\, x[p_j].
--   $$
--   That is, each agent (decision point) puts behavioral probability at most $\varepsilon$ on any action whose local value, evaluated with the player's own strategy $x$ for the continuation, is not maximal.
--   2. A profile is an **$\varepsilon$-extensive-form perfect equilibrium** if every player $i$ plays an $\varepsilon$-perfect agent best response to its utility vector $u_i(x_{-i})$.
--   3. A profile $x$ is an **extensive-form perfect equilibrium (EFPE)** if it is a limit of $\varepsilon(t)$-extensive-form perfect equilibria $x(t)$ with $\varepsilon(t) > 0$ and $\varepsilon(t) \to 0$.
--
--   The difference from quasi-perfection (van Damme 1984) is that the local value uses the player's own future trembles $x$, whereas quasi-perfection compares optimal continuation values $u^*$. EFPE is one of the refinements in the paper's Figure 3 (Appendix B), which shows it refining sequential, subgame-perfect and Nash equilibria.
--
--   **Formalization Note** $W_x(\sigma)$ is `subVal u x σ`; the subtree relation is the ancestor relation `Anc σ τ` of the tree-form decision problem.
-- source:
--   Selten 1975, Reexamination of the perfectness concept for equilibrium points in extensive games, Int. J. Game Theory 4; arXiv:2602.10096v1 Appendix B, Figure 3 (p. 20)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

noncomputable section

namespace ProperEqExtensive

open Classical

namespace TFDP

variable (T : TFDP)

/-- The conditional expected value of the subtree below the sequence `σ` under the strategy `x`
and the utility vector `u`: `W_x(σ) = (∑_{τ ⪯ σ} u[τ] x[τ]) / x[σ]`, where `τ ⪯ σ` ranges over
the sequences of the subtree rooted at `σ` (`σ` included). -/
def subVal (u x : Fin T.m → ℝ) (σ : Fin T.m) : ℝ :=
  (∑ τ ∈ Finset.univ.filter (fun τ => T.Anc σ τ), u τ * x τ) / x σ

/-- `x` is an `ε`-perfect best response to `u` in the agent normal form (Selten 1975), written in
sequence form: `x ∈ X` is fully mixed and, at every decision point `j`, an action `a` whose local
(conditional) value `W_x(ja)` is smaller than that of another action `a'` at `j` has behavioral
probability at most `ε`, i.e. `x[ja] ≤ ε · x[p_j]`. The local value evaluates the continuation
with the player's own strategy `x` (not an optimal continuation, as in quasi-perfection). -/
def IsAgentPerfectBR (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) : Prop :=
  x ∈ T.seqPoly ∧ (∀ σ, 0 < x σ) ∧
    ∀ j, ∀ a ∈ T.acts j, ∀ a' ∈ T.acts j, T.subVal u x a < T.subVal u x a' →
      x a ≤ ε * x (T.parent j)

end TFDP

namespace EFG

variable (Γ : EFG)

/-- `ε`-extensive-form perfect equilibrium: every player's strategy is an `ε`-perfect best
response, in the agent normal form, to its utility vector. -/
def IsEpsExtPerfectEq (ε : ℝ) (x : Γ.Profile) : Prop :=
  ∀ i, (Γ.T i).IsAgentPerfectBR (Γ.uvec i x) ε (x i)

/-- Extensive-form (trembling-hand) perfect equilibrium (Selten 1975): a limit of
`ε(t)`-extensive-form perfect equilibria with `ε(t) > 0`, `ε(t) → 0`. -/
def IsExtPerfectEq (x : Γ.Profile) : Prop :=
  ∃ (xt : ℕ → Γ.Profile) (εt : ℕ → ℝ), (∀ t, 0 < εt t) ∧ Tendsto εt atTop (𝓝 0) ∧
    Tendsto xt atTop (𝓝 x) ∧ ∀ t, Γ.IsEpsExtPerfectEq (εt t) (xt t)

end EFG

end ProperEqExtensive


