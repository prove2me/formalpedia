-- Prove2me | Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional
-- name    : BudgetWelfare_SMProportional
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:21.59066+00:00
-- url     : https://prove2.me/theorems/fd67ee19-9a01-57c1-9077-37324f96b1a2
-- title:
--   Single-minded profiles and single-minded proportionality
-- statement:
--   A vote is single-minded if it puts the whole budget on one alternative, and a profile is single-minded if all its votes are. A mechanism is **single-minded proportional** if on every single-minded profile it returns the average of the votes, $A(P) = \frac1n\sum_i p_i$.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.1, p. 6 (PDF p. 7)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- A vote `p_i ∈ Δ(m−1)` is **single-minded** if there is an alternative `j` with `p_{i,j} = 1`;
a profile is single-minded if all votes are (§3.1, p. 6, PDF p. 7). -/
def IsSingleMinded {n m : ℕ} (P : Profile n m) : Prop :=
  ∀ i, ∃ j, vote P i j = 1

/-- A mechanism is **single-minded proportional** (§3.1, p. 6, PDF p. 7) if for every single-minded
profile `P ∈ 𝒫_{n,m}` (`n ≥ 1`, `m ≥ 2`) it returns the average of the votes,
`A(P) = (1/n) Σ_{i ∈ [n]} p_i`. -/
def SMProportional (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, IsSingleMinded P →
    A P = fun j => (1 / (n : ℝ)) * ∑ i, vote P i j

end BudgetWelfare


