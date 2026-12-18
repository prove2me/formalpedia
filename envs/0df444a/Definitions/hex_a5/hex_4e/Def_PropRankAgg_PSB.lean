-- Prove2me | Definitions.hex_a5.hex_4e.Def_PropRankAgg_PSB
-- name    : PropRankAgg_PSB
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:45.146167+00:00
-- url     : https://prove2.me/theorems/a54e6107-c846-5bca-a79e-686a5ff07b83
-- title:
--   The Proportional Sequential Borda rule (budgets and outputs, any tie-breaking)
-- statement:
--   $X_1 = C$, $b_1(\succ) = R(\succ)\binom m2$. In round $i = 1, \dots, m$ PSB picks $x^* \in \arg\max_{x \in X_i} U(b_i, x, X_i)$ (ties broken arbitrarily), places it at position $i$, sets $X_{i+1} = X_i \setminus \{x^*\}$ and
--   $$b_{i+1}(\succ) = b_i(\succ) - \min\left(\frac{(m-i)\, u(\succ, x^*, X_i)\, b_i(\succ)}{U(b_i, x^*, X_i)},\ b_i(\succ)\right).$$
--
--   **Formalization Note** Given the output $\rhd$ the budgets are determined (`psbBudget`); $\rhd$ is a PSB output iff each $x_i$ is in the round's argmax. Division by $U = 0$ (round $m$, or a zero-budget state) gives payment $0$ by Lean's $t/0 = 0$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, §4, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- The **budgets of the Proportional Sequential Borda rule** along the output `▷ = o`
(arXiv:2508.16177v2, §4, p. 9, PDF 10). `psbBudget R o k` is the paper's `b_{k+1}`:
`b₁(≻) = R(≻) · C(m,2)` and, if `x* = x_i` is the candidate placed at position `i` (`i = k + 1`),
`b_{i+1}(≻) = b_i(≻) - min((m - i) · u(≻, x*, X_i) · b_i(≻) / U(b_i, x*, X_i), b_i(≻))`.

**Formalization Note** Rounds are indexed from `0` (`k = i - 1`); `x_i = o.symm ⟨k, _⟩` and
`X_i = laterCands o k`. The printed payment divides by `U(b_i, x*, X_i)`, which is `0` in round `m`
(`X_m` is a singleton; the paper's proof sets the payment for `x_m` to `0`) and in a zero-budget state;
Lean's convention `t / 0 = 0` makes the payment `0` there. Past round `m` the budgets stay constant
(those values are never used). -/
noncomputable def psbBudget {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : ℕ → Ranking m → ℝ
  | 0 => fun p => R p * (m.choose 2 : ℝ)
  | k + 1 => fun p =>
      if h : k < m then
        psbBudget R o k p -
          min (((m : ℝ) - ((k : ℝ) + 1)) * (candUtil p (o.symm ⟨k, h⟩) (laterCands o k) : ℝ) *
                psbBudget R o k p / borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k))
            (psbBudget R o k p)
      else psbBudget R o k p

/-- `▷ = o` is a ranking the **Proportional Sequential Borda rule** (PSB) can output on `R`
(arXiv:2508.16177v2, §4, p. 9, PDF 10): in every round `i = 1, …, m` the candidate `x_i` placed at
position `i` maximizes the Borda score `U(b_i, x, X_i)` over `x ∈ X_i` (ties broken arbitrarily), where
the budgets `b_i` are those of `psbBudget`.

**Formalization Note** The rule is a relation: `o` is a PSB output iff it is produced by *some*
tie-breaking, so statements about every PSB output hold for every tie-breaking order. Since every
round's argmax is over a nonempty finite set, every profile has at least one PSB output. -/
def IsPSBOutput {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∀ (k : ℕ) (h : k < m), ∀ y ∈ laterCands o k,
    borda (psbBudget R o k) y (laterCands o k) ≤
      borda (psbBudget R o k) (o.symm ⟨k, h⟩) (laterCands o k)

end PropRankAgg


