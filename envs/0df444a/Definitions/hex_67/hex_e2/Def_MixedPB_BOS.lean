-- Prove2me | Definitions.hex_67.hex_e2.Def_MixedPB_BOS
-- name    : MixedPB_BOS
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T01:10:06.670823+00:00
-- url     : https://prove2.me/theorems/67e20ec8-5a6f-5783-b8cf-bac283ac8c28
-- title:
--   Adapted Method of Equal Shares with Bounded Overspending (BOS)
-- statement:
--   The **Method of Equal Shares with Bounded Overspending (BOS)** of Papasotiropoulos et al. (2025), adapted to the mixed-rules framework (Appendix E).
--
--   Voters $i\in N$ start with budgets $b_i$, computed from the pre-selected projects $P_0$ by one of the pre-allocation methods of Section 4; in the standard setting $b_i=B/n$.
--
--   **$(\alpha,\rho)$-affordability.** For $0<\alpha\le1$ and $\rho\ge0$, an unselected project $p$ is $(\alpha,\rho)$-affordable if
--
--   $$
--   \alpha\cdot c(p)=\sum_{i\in N_p}\min\bigl(b_i,\ \alpha\rho\, c(p)\bigr).
--   $$
--
--   **Step.** Among the projects $p$ that fit into the remaining budget ($p\notin S$ and $c(S)+c(p)\le B$) and are $(\alpha,\rho)$-affordable, BOS buys one minimizing $\rho/\alpha$. Each supporter is then charged its full share $\rho\,c(p)$, and a budget that would become negative is set to zero:
--
--   $$
--   b'_i=\begin{cases}\max\bigl(0,\ b_i-\rho\, c(p)\bigr) & i\in N_p,\\ b_i & \text{otherwise.}\end{cases}
--   $$
--
--   The remaining budget $B-c(S)$ is tracked separately and need not equal $\sum_i b_i$. Ties are broken arbitrarily.
--
--   **Stop.** BOS stops when no unselected project fits into the remaining budget, or when no project that fits has a supporter with positive budget.
--
--   The Lean relation `BOSRun I B b S bf T` states that, starting from budgets $b$ and selected set $S$, some run ends with budgets $b_f$ and outcome $T$. `IsBOSOutcome I B b P₀ P*` states that $P^*$ is reachable from $(b,P_0)$.
--
--   **Formalization Note.** The paper states the second stopping condition as "no voters with positive budget who support an unselected project". Here it is restricted to projects that fit into the remaining budget, the only ones BOS can still buy. Otherwise a run could get stuck when only unaffordable projects have funded supporters.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Method of Equal Shares with Bounded Overspending' (citing Papasotiropoulos et al. 2025)

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- `(α, ρ)`-affordability of BOS (Appendix E; Papasotiropoulos et al. 2025):
`α · c(p) = ∑_{i∈N_p} min(b_i, α·ρ·c(p))`, with `0 < α ≤ 1` and `ρ ≥ 0`. -/
def BOSAffordable (I : Instance n P) (b : Fin n → ℝ) (p : P) (α ρ : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ ρ ∧
    α * I.cost p = ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p)

/-- BOS budget update after buying `p` with parameter `ρ`: each supporter is charged
`ρ·c(p)`, and a budget that would become negative is set to zero. -/
def bosUpdate (I : Instance n P) (b : Fin n → ℝ) (p : P) (ρ : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ supporters I p then max 0 (b i - ρ * I.cost p) else b i

/-- Run relation of the Method of Equal Shares with Bounded Overspending, adapted to the
mixed-rules framework (Appendix E), with arbitrary tie-breaking. `BOSRun I B b S bf T`:
starting from voter budgets `b` (computed by a pre-allocation method) and selected set `S`,
the rule can end with budgets `bf` and outcome `T`. Each step buys a project that fits into
the remaining budget `B - c(S)` and is `(α, ρ)`-affordable with `ρ / α` minimal among all
such projects and parameters. The rule stops when no unselected project fits into the
remaining budget, or when no project that fits has a supporter with positive budget. -/
inductive BOSRun (I : Instance n P) (B : ℝ) :
    (Fin n → ℝ) → Finset P → (Fin n → ℝ) → Finset P → Prop
  | stop (b : Fin n → ℝ) (S : Finset P)
      (hstop : ExhaustiveAt I B S ∨
        ∀ q, AffordableAt I B S q → ∀ i ∈ supporters I q, b i ≤ 0) :
      BOSRun I B b S b S
  | step (b : Fin n → ℝ) (S : Finset P) (bf : Fin n → ℝ) (T : Finset P) (p : P) (α ρ : ℝ)
      (haff : AffordableAt I B S p)
      (hbos : BOSAffordable I b p α ρ)
      (hmin : ∀ q α' ρ', AffordableAt I B S q → BOSAffordable I b q α' ρ' → ρ / α ≤ ρ' / α')
      (hrest : BOSRun I B (bosUpdate I b p ρ) (insert p S) bf T) :
      BOSRun I B b S bf T

/-- `Pstar` is an outcome of adapted BOS with budget `B`, pre-selected projects `P₀`,
and initial voter budgets `b` (the output of a pre-allocation method). -/
def IsBOSOutcome (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (P₀ Pstar : Finset P) : Prop :=
  ∃ bf, BOSRun I B b P₀ bf Pstar

end MixedPB


