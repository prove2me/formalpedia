-- Prove2me | Definitions.hex_a5.hex_d0.Def_PropRankAgg_PairPriceable
-- name    : PropRankAgg_PairPriceable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:52.886713+00:00
-- url     : https://prove2.me/theorems/a5d0eccc-fb5b-54af-9582-396103de2e3a
-- title:
--   Pair-priceability (Definition 5.2)
-- statement:
--   $\rhd = x_1, \dots, x_m$ is **pair-priceable** for $R$ if there is $\pi : \mathcal R \times A(\rhd) \to [0,1]$ with
--   1. $\pi(\succ, (x_i, x_j)) \le u(\succ, x_i, \{x_i, x_j\})$;
--   2. $\sum_{(x_i,x_j) \in A(\rhd)} \pi(\succ, (x_i, x_j)) \le \binom m2 R(\succ)$ for all $\succ$;
--   3. $\sum_{\succ} \pi(\succ, (x_i, x_j)) \le 1$ for all $(x_i, x_j) \in A(\rhd)$;
--   4. $\sum_{\succ} \sum_{(x_i,x_j) \in A(\rhd)} \pi(\succ, (x_i, x_j)) > \binom m2 - 1$.
--
--   **Formalization Note** $\pi$ is a total function; only its values on $A(\rhd)$ enter.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Definition 5.2, p. 15 (PDF 16)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- **Pair-priceability** (Definition 5.2, arXiv:2508.16177v2, p. 15, PDF 16). A ranking
`▷ = x₁, …, x_m` is pair-priceable for a profile `R` if there is a payment function
`π : ℛ × A(▷) → [0, 1]` such that
1. `π(≻, (xᵢ, xⱼ)) ≤ u(≻, xᵢ, {xᵢ, xⱼ})` for all `≻ ∈ ℛ` and `(xᵢ, xⱼ) ∈ A(▷)`,
2. `∑_{(xᵢ, xⱼ) ∈ A(▷)} π(≻, (xᵢ, xⱼ)) ≤ C(m,2) · R(≻)` for all `≻ ∈ ℛ`,
3. `∑_{≻ ∈ ℛ} π(≻, (xᵢ, xⱼ)) ≤ 1` for all `(xᵢ, xⱼ) ∈ A(▷)`,
4. `∑_{≻ ∈ ℛ} ∑_{(xᵢ, xⱼ) ∈ A(▷)} π(≻, (xᵢ, xⱼ)) > C(m,2) - 1` (strict).

**Formalization Note** `π` is a function on all of `ℛ × C²`; only its values on pairs in
`A(▷) = pairSet o` enter the conditions, so it is a function on `ℛ × A(▷)`. The range `[0, 1]` is the
first condition. -/
def PairPriceable {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∃ π : Ranking m → Fin m × Fin m → ℝ,
    (∀ p, ∀ xy ∈ pairSet o, 0 ≤ π p xy ∧ π p xy ≤ 1) ∧
    (∀ p, ∀ xy ∈ pairSet o, π p xy ≤ (candUtil p xy.1 {xy.1, xy.2} : ℝ)) ∧
    (∀ p, ∑ xy ∈ pairSet o, π p xy ≤ (m.choose 2 : ℝ) * R p) ∧
    (∀ xy ∈ pairSet o, ∑ p, π p xy ≤ 1) ∧
    (m.choose 2 : ℝ) - 1 < ∑ p, ∑ xy ∈ pairSet o, π p xy

end PropRankAgg


