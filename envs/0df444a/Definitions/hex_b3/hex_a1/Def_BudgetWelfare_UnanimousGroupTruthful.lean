-- Prove2me | Definitions.hex_b3.hex_a1.Def_BudgetWelfare_UnanimousGroupTruthful
-- name    : BudgetWelfare_UnanimousGroupTruthful
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:28.329602+00:00
-- url     : https://prove2.me/theorems/b3a1d303-b226-5ff9-aacc-f35b8d95d158
-- title:
--   Unanimous-group truthfulness
-- statement:
--   A mechanism is **unanimous-group truthful** if for all $n$, $m \ge 2$, profiles $P$, groups $N \subseteq [n]$ of voters with identical votes and misreports $p'_i$ ($i \in N$), $u_i(A(P)) \ge u_i(A(P'))$ for all $i \in N$, where $P'$ is $P$ with every $i \in N$ voting $p'_i$.
--
--   **Formalization Note** The paper writes $N \subset [n]$; it is read as $N \subseteq [n]$.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Appendix B.5, p. 43 (PDF p. 44)

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- A mechanism is **unanimous-group truthful** (Appendix B.5, p. 43, PDF p. 44) if for all
`n ∈ ℕ`, `m ≥ 2`, profiles `P ∈ 𝒫_{n,m}`, voter groups `N ⊆ [n]` with `p_i = p_h` for all
`i, h ∈ N`, and misreports `p'_i ∈ Δ(m−1)` for `i ∈ N`, `u_i(A(P)) ≥ u_i(A(P'))` for all `i ∈ N`,
where `P'` is `P` with each voter `i ∈ N` voting `p'_i` (utilities measured with the true votes).

**Formalization Note** The paper writes `N ⊂ [n]`; it is read as `N ⊆ [n]` (`N = [n]` allowed). -/
def UnanimousGroupTruthful (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ (P : Profile n m) (N : Finset (Fin n)),
    (∀ i ∈ N, ∀ h ∈ N, P i = P h) → ∀ p' : Fin n → stdSimplex ℝ (Fin m),
      ∀ i ∈ N, utility P i (A (fun h => if h ∈ N then p' h else P h)) ≤ utility P i (A P)

end BudgetWelfare


