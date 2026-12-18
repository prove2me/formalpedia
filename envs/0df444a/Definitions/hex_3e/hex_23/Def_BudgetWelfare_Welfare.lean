-- Prove2me | Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
-- name    : BudgetWelfare_Welfare
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:16.681004+00:00
-- url     : https://prove2.me/theorems/3e23ca84-2aab-5ab6-91f4-553fda89306e
-- title:
--   Overlap utilities, social welfare, welfare-optimal allocations and welfare approximation
-- statement:
--   The overlap of $v, w \in \mathbb R^m$ is $\sqcap(v,w) = \sum_j \min(v_j, w_j)$; voter $i$'s utility for $a$ is $u_i(a) = \sqcap(p_i, a)$, and the social welfare is $w(a) = \sum_i u_i(a)$. An allocation $a^{Opt} \in \Delta(m-1)$ is welfare-optimal if it maximizes $w$ over $\Delta(m-1)$; $w_{Opt} = w(a^{Opt})$. A mechanism attains a welfare approximation of $\alpha(n,m)$ if $w_{Opt}/w(A(P)) \le \alpha(n,m)$ for all $n$, $m \ge 2$ and $P \in \mathcal P_{n,m}$.
--
--   **Formalization Note** The ratio is cross-multiplied: $w(b) \le \alpha(n,m)\, w(A(P))$ for all $b \in \Delta(m-1)$ (so $w(A(P)) = 0$ counts as ratio $+\infty$, as in the paper).
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §2, p. 4 (PDF p. 5)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- The **overlap** `⊓(v, w) = Σ_{j ∈ [m]} min(v_j, w_j)` of two vectors of `ℝ^m`
(§2, p. 4, PDF p. 5). -/
def overlap {m : ℕ} (v w : Fin m → ℝ) : ℝ := ∑ j, min (v j) (w j)

/-- The **utility** `u_i(a) = ⊓(p_i, a)` of voter `i` for an allocation `a` (§2, p. 4,
PDF p. 5). -/
def utility {n m : ℕ} (P : Profile n m) (i : Fin n) (a : Fin m → ℝ) : ℝ :=
  overlap (fun j => vote P i j) a

/-- The (utilitarian) **social welfare** `w(a) = Σ_{i ∈ [n]} u_i(a)` (§2, p. 4, PDF p. 5). -/
def welfare {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : ℝ := ∑ i, utility P i a

/-- `a^Opt ∈ argmax {w(a) | a ∈ Δ(m−1)}`: `a` is a **welfare-optimal allocation** for `P`
(§2, p. 4, PDF p. 5); `w_Opt = w(a^Opt)`. -/
def IsWelfareOptimal {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  a ∈ stdSimplex ℝ (Fin m) ∧ ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ welfare P a

/-- A mechanism **achieves a welfare approximation of** `α : ℕ × ℕ → ℝ` (§2, p. 4, PDF p. 5) if
for all `n ∈ ℕ`, `m ≥ 2` and every `P ∈ 𝒫_{n,m}`, `w_Opt / w(A(P)) ≤ α(n, m)`.

**Formalization Note** The ratio is cross-multiplied: `w(b) ≤ α(n,m) · w(A(P))` for every
`b ∈ Δ(m−1)`, i.e. `w_Opt ≤ α(n,m) · w(A(P))`. This is the paper's ratio bound read with
`w_Opt / 0 = +∞` (Lean's `x / 0 = 0` would make a quotient bound vacuous when `w(A(P)) = 0`).
`α(n)` and `α(m)` are the cases `fun n _ => α n` and `fun _ m => α m`. -/
def AttainsApprox (A : Mechanism) (α : ℕ → ℕ → ℝ) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m,
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ α n m * welfare P (A P)

end BudgetWelfare


