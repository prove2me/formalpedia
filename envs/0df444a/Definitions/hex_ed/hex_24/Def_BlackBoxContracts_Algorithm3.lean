-- Prove2me | Definitions.hex_ed.hex_24.Def_BlackBoxContracts_Algorithm3
-- name    : BlackBoxContracts_Algorithm3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:53:41.891844+00:00
-- url     : https://prove2.me/theorems/ed24a66f-bab4-5fe3-a39f-33add9b40c84
-- title:
--   Algorithm 3: black-box robustness contract for submodular rewards
-- statement:
--   This file defines the contract computed by **Algorithm 3** (*Black-Box Robustness for Submodular Rewards*) of Dütting–Ezra–Feldman–Kesselheim, as an explicit function of a rational instance.
--
--   The instance has $n$ agents and $m$ actions. Action $j$ is owned by agent $\mathrm{owner}(j)$ and has cost $c_j$, and $f : 2^{[m]} \to \mathbb Q$ is the reward function. The algorithm also receives a contract $\alpha^\star$ and a set $S^\star$, which in the application is a pure Nash equilibrium of $\alpha^\star$. Write $\Sigma = \sum_i \alpha^\star_i$, let $A_0 = \{j : c_j = 0\}$, let $S^\star_i$ be the actions of agent $i$ in $S^\star$, and let $S^\star_{-i} = S^\star \setminus S^\star_i$. The output contract $\alpha$ is defined by cases:
--
--   1. If $\Sigma \ge 1$, then $\alpha = 0$.
--   2. **(Case A)** Otherwise, if $f(A_0) \ge \tfrac{2}{17}(1-\Sigma)\,f(S^\star)$, then $\alpha_i = \tfrac{1}{2n+2}$ for every agent $i$.
--   3. Otherwise, if some agent has $\alpha^\star_i > 3/4$, let $i^\star$ be the first such agent.
--      - **(Case B)** If $(1-\alpha^\star_{i^\star})\,f(S^\star_{i^\star}) \ge 4\,f(S^\star_{-i^\star})$, then $\alpha_{i^\star} = \tfrac{1+\alpha^\star_{i^\star}}{2}$ and $\alpha_i = 0$ for $i \neq i^\star$.
--      - **(Case C)** Otherwise $\alpha_{i^\star} = \varepsilon$ and $\alpha_i = 2\alpha^\star_i + \varepsilon$ for $i \ne i^\star$, where $\varepsilon = \Sigma/(8n+8)$.
--   4. **(Case D)** Otherwise all shares are at most $3/4$. Let $B$ be the bundle given by `algorithm3Bundle`: the first agent with $\alpha^\star_i \ge 1/4$ if there is one, and otherwise the agents $j$ with $\sum_{l \le j} \alpha^\star_l \le 3/4$. Let $B'$ be whichever of $B$ and its complement $N \setminus B$ has the larger value $f\big(\bigcup_{i \in B'} S^\star_i\big)$, with ties going to $B$. Then $\alpha_i = \tfrac76 \alpha^\star_i + \varepsilon$ for $i \in B'$ and $\alpha_i = \varepsilon$ otherwise, where again $\varepsilon = \Sigma/(8n+8)$.
--
--   The function evaluates $f$ at six sets only: $S^\star$, $A_0$, $S^\star_{-i^\star}$, $S^\star_{i^\star}$, $\bigcup_{i \notin B} S^\star_i$ and $\bigcup_{i \in B} S^\star_i$. All of these can be computed from the input without knowing $f$, so the contract can be computed with six non-adaptive value queries.
--
--   **Differences from the printed algorithm.**
--
--   - The algorithm returns the zero contract when $\Sigma \ge 1$. Then $(1-\Sigma) f(S^\star) \le 0$, so the zero contract already meets the guarantee.
--   - Case A uses $\varepsilon = 1/(2n+2)$ instead of $1/(2n)$, so the share is defined also for $n = 0$.
--   - Cases C and D add $\varepsilon = \Sigma/(8n+8) > 0$ to every share. The printed algorithm adds nothing, but its analysis invokes the Scaling-for-Robustness Lemma (Lemma 3.6), which requires $\varepsilon > 0$.
--   - The agent $i^\star$ is chosen as the first agent with $\alpha^\star_i > 3/4$. There is at most one such agent when $\Sigma < 1$.
--   - The bundles of line 12 are $B$ and its complement, as described above. When every agent has share below $1/4$, each of these bundles has total share at most $3/4$ whenever $\Sigma < 1$.
--
--   With these changes the analysis of Appendix B still yields the guarantee $\tfrac1{224}(1-\Sigma)f(S^\star)$ for every CCE of $\alpha$.
-- source:
--   Dütting–Ezra–Feldman–Kesselheim, Black-Box Lifting and Robustness Theorems for Multi-Agent Contracts, arXiv:2511.19358v1, Algorithm 3 (p. 27) and its analysis in Appendix B (pp. 27–30)

import Mathlib

set_option autoImplicit false

namespace BlackBoxContracts

/-- The two bundles of Case D of Algorithm 3 (arXiv:2511.19358v1, Algorithm 3, line 12, p. 27),
computed in polynomial time: if some agent has share at least `1/4`, the first such agent alone;
otherwise the agents `j` whose prefix sum `∑_{l ≤ j} α_l` is at most `3/4`. The other bundle is the
complement. -/
def algorithm3Bundle {n : ℕ} (αs : Fin n → ℚ) : Finset (Fin n) :=
  match (List.finRange n).find? (fun i => decide (1 / 4 ≤ αs i)) with
  | some i => {i}
  | none => Finset.univ.filter fun j => ∑ l ∈ Finset.univ.filter (fun l => l ≤ j), αs l ≤ 3 / 4

/-- **Algorithm 3 (Black-Box Robustness for Submodular Rewards)** (arXiv:2511.19358v1, p. 27), as an
explicit function of the instance (owners, costs), the contract `α⋆ = αs`, the PNE `S⋆ = Ss` and the
reward `f`, which it reads at six sets only (value queries). Differences from the printed algorithm:
* if `∑ α⋆ ≥ 1` the zero contract is returned (every contract is then good enough);
* Case A pays `1/(2n+2)` to every agent instead of `1/(2n)` (defined also for `n = 0`);
* Cases C and D add `ε = (∑_i α⋆_i)/(8n+8)` to every share, so that Lemma 3.6 (which needs `ε > 0`)
  applies;
* the agent `i⋆` of line 5 is the first agent with `α⋆_i > 3/4`, and the bundles of line 12 are
  `algorithm3Bundle` and its complement. -/
def algorithm3 {n m : ℕ} (owner : Fin m → Fin n) (f : Finset (Fin m) → ℚ) (c : Fin m → ℚ)
    (αs : Fin n → ℚ) (Ss : Finset (Fin m)) : Fin n → ℚ :=
  if 1 - ∑ i, αs i ≤ 0 then fun _ => 0
  else if 2 / 17 * ((1 - ∑ i, αs i) * f Ss) ≤ f (Finset.univ.filter fun j => c j = 0) then
    fun _ => 1 / (2 * n + 2)
  else
    match (List.finRange n).find? (fun i => decide (3 / 4 < αs i)) with
    | some i =>
      if 4 * f (Ss.filter fun j => owner j ≠ i) ≤ (1 - αs i) * f (Ss.filter fun j => owner j = i) then
        fun j => if j = i then (1 + αs i) / 2 else 0
      else fun j => 2 * (if j ≠ i then αs j else 0) + (∑ l, αs l) / (8 * n + 8)
    | none =>
      fun j => 7 / 6 * (if j ∈ (if f (Ss.filter fun x => owner x ∉ algorithm3Bundle αs) ≤
          f (Ss.filter fun x => owner x ∈ algorithm3Bundle αs) then algorithm3Bundle αs
          else (algorithm3Bundle αs)ᶜ) then αs j else 0) + (∑ l, αs l) / (8 * n + 8)

end BlackBoxContracts


