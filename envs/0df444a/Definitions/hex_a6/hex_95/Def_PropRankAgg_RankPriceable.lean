-- Prove2me | Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable
-- name    : PropRankAgg_RankPriceable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:43.023157+00:00
-- url     : https://prove2.me/theorems/a69548a5-b59e-5ed0-bc8e-9442756295fa
-- title:
--   Rank-priceability (Definition 4.1)
-- statement:
--   $\rhd = x_1, \dots, x_m$ is **rank-priceable** for $R$ if there is $\pi : \mathcal R \times C \to \mathbb R$ with
--   1. $0 \le \pi(\succ, x_i) \le u(\succ, x_i, \{x_i, \dots, x_m\})$ for all $\succ$ and $x_i$;
--   2. $\sum_{x_i \in C} \pi(\succ, x_i) \le \binom m2 R(\succ)$ for all $\succ$;
--   3. $\sum_{\succ} \pi(\succ, x_i) \le m - i$ for all $i \in \{1, \dots, m\}$;
--   4. $\sum_{\succ} \sum_{x_i} \pi(\succ, x_i) > \binom m2 - 1$.
--
--   **Formalization Note** Payments are indexed by candidates; candidate $x$ sits at 1-based position $o(x) + 1$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Definition 4.1, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- **Rank-priceability** (Definition 4.1, arXiv:2508.16177v2, p. 8, PDF 9). A ranking
`▷ = x₁, …, x_m` is rank-priceable for a profile `R` if there is a payment function
`π : ℛ × C → ℝ` such that
1. `0 ≤ π(≻, xᵢ) ≤ u(≻, xᵢ, {xᵢ, …, x_m})` for all `≻ ∈ ℛ` and `xᵢ ∈ C`,
2. `∑_{xᵢ ∈ C} π(≻, xᵢ) ≤ C(m,2) · R(≻)` for all `≻ ∈ ℛ`,
3. `∑_{≻ ∈ ℛ} π(≻, xᵢ) ≤ m - i` for all `i ∈ {1, …, m}`,
4. `∑_{≻ ∈ ℛ} ∑_{xᵢ ∈ C} π(≻, xᵢ) > C(m,2) - 1` (strict).

**Formalization Note** Payments are indexed by candidates `x : Fin m`; the candidate `x` sits at
1-based position `i = o x + 1` of `▷ = o`, so `{xᵢ, …, x_m} = laterCands o (o x)` and the cost bound
`m - i` is `m - (o x + 1)`, computed in `ℝ`. -/
def RankPriceable {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∃ π : Ranking m → Fin m → ℝ,
    (∀ p x, 0 ≤ π p x ∧ π p x ≤ (candUtil p x (laterCands o (o x)) : ℝ)) ∧
    (∀ p, ∑ x, π p x ≤ (m.choose 2 : ℝ) * R p) ∧
    (∀ x, ∑ p, π p x ≤ (m : ℝ) - ((o x : ℕ) + 1 : ℝ)) ∧
    (m.choose 2 : ℝ) - 1 < ∑ p, ∑ x, π p x

end PropRankAgg


