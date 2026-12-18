-- Prove2me | Definitions.hex_4d.hex_30.Def_PropRankAgg_RMES
-- name    : PropRankAgg_RMES
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:42.850224+00:00
-- url     : https://prove2.me/theorems/4d30b8e9-920f-5fd0-a094-3e13db19d25f
-- title:
--   The Ranked Method of Equal Shares: prices $\rho_x$, budgets, partial runs and runs
-- statement:
--   $b_1(\succ) = R(\succ)\binom m2$, $X_1 = C$. In round $i \in \{1, \dots, m-2\}$, for $x \in X_i$ let $\rho_x$ be the least $\rho \ge 0$ with $\sum_{\succ} \min(\rho\, b_1(\succ)\, u(\succ, x, X_i),\ b_i(\succ),\ u(\succ, x, X_i)) = m - i$ ($\rho_x = \infty$ if there is none); RMES picks $x_i$ minimizing $\rho_x$ (ties arbitrary), and $b_{i+1}(\succ) = b_i(\succ) - \min(\rho_{x_i} b_1(\succ) u(\succ, x_i, X_i), b_i(\succ), u(\succ, x_i, X_i))$. The last two candidates $x, y$ are ordered by majority of the remaining budgets: $x$ ahead of $y$ if $\sum_{\succ: x \succ y} b_{m-1}(\succ) \ge \sum_{\succ : y \succ x} b_{m-1}(\succ)$ (ties arbitrary).
--
--   **Formalization Note** A run carries the output and the prices $\rho_i$; `IsRMESPrice` is the least-solution condition and the absence of a solution is $\rho_x = \infty$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Appendix A, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- The amount `∑_{≻ ∈ ℛ} min(ρ · b₁(≻) · u(≻, x, X), b(≻), u(≻, x, X))` that the rankings pay for
candidate `x` in the set `X` at price `ρ` in the **Ranked Method of Equal Shares**
(arXiv:2508.16177v2, Appendix A, p. 22, PDF 23), where `b₁` are the initial budgets and `b` the
current ones. -/
def rmesPay {m : ℕ} (b1 b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m)) (ρ : ℝ) : ℝ :=
  ∑ p, min (min (ρ * b1 p * (candUtil p x X : ℝ)) (b p)) (candUtil p x X : ℝ)

/-- `ρ` is the **RMES price** `ρ_x` of candidate `x` at cost `c` (arXiv:2508.16177v2, Appendix A,
p. 22): the least `ρ ≥ 0` with `∑_{≻} min(ρ b₁(≻) u(≻, x, X), b(≻), u(≻, x, X)) = c`.

**Formalization Note** The paper's "the value `ρ` such that …" is read as the least such value (the
left side is continuous and nondecreasing in `ρ`, so all solutions give the same payments). When no
`ρ ≥ 0` solves the equation the price is `ρ_x = ∞`, i.e. no `ρ` satisfies `IsRMESPrice`. -/
def IsRMESPrice {m : ℕ} (b1 b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m)) (c ρ : ℝ) :
    Prop :=
  0 ≤ ρ ∧ rmesPay b1 b x X ρ = c ∧ ∀ ρ', 0 ≤ ρ' → rmesPay b1 b x X ρ' = c → ρ ≤ ρ'

/-- The **budgets of RMES** along the output `▷ = o` with prices `ρ` (arXiv:2508.16177v2,
Appendix A, p. 22): `rmesBudget R o ρ k` is the paper's `b_{k+1}`, with `b₁(≻) = R(≻) · C(m,2)` and,
for the candidate `x_i` bought in round `i = k + 1 ∈ {1, …, m - 2}` at price `ρ_i = ρ k`,
`b_{i+1}(≻) = b_i(≻) - min(ρ_i · b₁(≻) · u(≻, x_i, X_i), b_i(≻), u(≻, x_i, X_i))`.

**Formalization Note** `x_i = o.symm ⟨k, _⟩` and `X_i = laterCands o k`. Budgets are only updated in
the rounds `i ≤ m - 2` in which RMES buys candidates; afterwards they stay constant. -/
noncomputable def rmesBudget {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) :
    ℕ → Ranking m → ℝ
  | 0 => fun p => R p * (m.choose 2 : ℝ)
  | k + 1 => fun p =>
      if h : k + 3 ≤ m then
        rmesBudget R o ρ k p -
          min (min (ρ k * (R p * (m.choose 2 : ℝ)) *
                (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ)) (rmesBudget R o ρ k p))
            (candUtil p (o.symm ⟨k, by omega⟩) (laterCands o k) : ℝ)
      else rmesBudget R o ρ k p

/-- The first `n` buying rounds of RMES are valid for the output `▷ = o` with prices `ρ`
(arXiv:2508.16177v2, Appendix A, p. 22): for every round `i = k + 1 ≤ n` (with `i ≤ m - 2`), the
candidate `x_i` at position `i` has finite price `ρ_{x_i} = ρ k` (cost `m - i`, current budgets
`b_i`), and `ρ k ≤ ρ_y` for every `y ∈ X_i` with a finite price `ρ_y` (candidates with `ρ_y = ∞` are
never preferred); ties are broken arbitrarily. -/
def IsRMESPartialRun {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ (k : ℕ) (h : k < m), k < n → k + 3 ≤ m →
    IsRMESPrice (rmesBudget R o ρ 0) (rmesBudget R o ρ k) (o.symm ⟨k, h⟩) (laterCands o k)
        ((m : ℝ) - ((k : ℝ) + 1)) (ρ k) ∧
      ∀ y ∈ laterCands o k, ∀ ρy,
        IsRMESPrice (rmesBudget R o ρ 0) (rmesBudget R o ρ k) y (laterCands o k)
          ((m : ℝ) - ((k : ℝ) + 1)) ρy → ρ k ≤ ρy

/-- `▷ = o` is a ranking that the **Ranked Method of Equal Shares** (RMES) can output on `R`, with
prices `ρ` (arXiv:2508.16177v2, Appendix A, p. 22, PDF 23): all buying rounds `i ∈ {1, …, m - 2}` are
valid (`IsRMESPartialRun`), and the last two candidates `x = x_{m-1}`, `y = x_m` are ordered by
majority with respect to the remaining budgets,
`∑_{≻ : x ≻ y} b_{m-1}(≻) ≥ ∑_{≻ : y ≻ x} b_{m-1}(≻)` (ties broken arbitrarily).

**Formalization Note** For `m ≤ 2` there is no buying round; for `m ≤ 1` there is no final step. -/
def IsRMESRun {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) (ρ : ℕ → ℝ) : Prop :=
  IsRMESPartialRun R o ρ (m - 2) ∧
    ∀ x y : Fin m, (o x : ℕ) + 2 = m → (o y : ℕ) + 1 = m →
      ∑ p ∈ Finset.univ.filter (fun p : Ranking m => p.Prefers y x), rmesBudget R o ρ (m - 2) p ≤
        ∑ p ∈ Finset.univ.filter (fun p : Ranking m => p.Prefers x y), rmesBudget R o ρ (m - 2) p

end PropRankAgg


