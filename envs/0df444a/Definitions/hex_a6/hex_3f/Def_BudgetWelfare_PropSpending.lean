-- Prove2me | Definitions.hex_a6.hex_3f.Def_BudgetWelfare_PropSpending
-- name    : BudgetWelfare_PropSpending
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:00.52808+00:00
-- url     : https://prove2.me/theorems/a63fe6b7-d22a-528e-957e-59ae71b87ffe
-- title:
--   Proportional spending
-- statement:
--   A mechanism satisfies **proportional spending** if for every profile and every $k \in [n]$, $\sqcap(A(P), \mu^k) \ge \min\big(\frac{n-k+1}{n}, \sum_j \mu^k_j\big)$. `PropSpendingAt P a` is the condition for one allocation at one profile.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.4.1, p. 13 (PDF p. 14)

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- At the profile `P`, the allocation `a` spends, for every `k ∈ [n]`, at least `(n−k+1)/n`
below the ceiling `μ^k` if possible: `⊓(a, μ^k) ≥ min((n − k + 1)/n, Σ_{j ∈ [m]} μ^k_j)`
(§3.4.1, p. 13, PDF p. 14). -/
def PropSpendingAt {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n →
    min (((n : ℝ) - k + 1) / n) (∑ j, mu P k j) ≤ overlap a (fun j => mu P k j)

/-- A mechanism satisfies **proportional spending** (§3.4.1, p. 13, PDF p. 14) if
`⊓(A(P), μ^k) ≥ min((n−k+1)/n, Σ_j μ^k_j)` for every profile `P ∈ 𝒫_{n,m}` (`n ≥ 1`, `m ≥ 2`)
and every `k ∈ [n]`. -/
def PropSpending (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, PropSpendingAt P (A P)

end BudgetWelfare


