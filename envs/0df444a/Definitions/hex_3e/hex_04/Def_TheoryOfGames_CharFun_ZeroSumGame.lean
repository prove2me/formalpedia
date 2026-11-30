-- Prove2me | Definitions.hex_3e.hex_04.Def_TheoryOfGames_CharFun_ZeroSumGame
-- name    : TheoryOfGames_CharFun_ZeroSumGame
-- status  : Definition
-- author  : @mikedeng1
-- created : 2026-10-01T03:34:29.533478+00:00
-- url     : https://prove2.me/theorems/3e0410b2-cdfd-489e-9b2d-e0fab5d56e2a
-- title:
--   Zero-sum n-person game in normalized form (25.1.3, (25:1))
-- statement:
--   A **zero-sum $n$-person game in normalized form** $\Gamma$ (11.2.3, 25.1.3) consists of the following data.
--
--   1. Players $k = 1, \dots, n$. Each player $k$ chooses a variable $\tau_k = 1, \dots, \beta_k$, where $\beta_k \geqq 1$ is the number of pure strategies of player $k$; each player is uninformed about the $n - 1$ other choices.
--   2. For every choice $(\tau_1, \dots, \tau_n)$, player $k$ gets the real amount $\mathcal H_k(\tau_1, \dots, \tau_n)$.
--   3. The game is zero-sum, (25:1):
--   $$\sum_{k=1}^{n} \mathcal H_k(\tau_1, \dots, \tau_n) \equiv 0 .$$
--
--   This is the object whose characteristic function is studied in §§25–27, and the class over which the existence claim of 26.1.1 ranges.
--
--   **Formalization Note** Players are indexed by `Fin n`, i.e. $0, \dots, n-1$ instead of $1, \dots, n$, and the strategies of player $k$ by `Fin (β k)`. The condition $\beta_k \geqq 1$ is a field of the structure. Payoffs are real numbers.
-- source:
--   von Neumann & Morgenstern, Theory of Games and Economic Behavior (60th-anniversary ed., Princeton 2007), p. 239, 25.1.3, (25:1)

import Mathlib

namespace TheoryOfGames.CharFun

/-- A zero-sum `n`-person game in normalized form (11.2.3, 25.1.3, (25:1)).
Players are `k : Fin n` (the book's players `1, …, n` are `0, …, n - 1` here). Player `k`
chooses `τ k : Fin (β k)`, i.e. one of `β k ≥ 1` pure strategies (the book's
`τ_k = 1, …, β_k`), each player uninformed about the others' choices. When the strategy
profile `τ = (τ₁, …, τₙ)` is played, player `k` receives `H τ k` (the book's `ℋ_k(τ₁, …, τₙ)`),
and the game is zero-sum: `∑ k, H τ k = 0` for every profile, which is (25:1). -/
structure ZeroSumGame (n : ℕ) where
  /-- `β k` is the number of pure strategies of player `k`. -/
  β : Fin n → ℕ
  /-- Every player has at least one pure strategy. -/
  β_pos : ∀ k, 0 < β k
  /-- `H τ k = ℋ_k(τ₁, …, τₙ)`, the amount player `k` gets. -/
  H : ((k : Fin n) → Fin (β k)) → Fin n → ℝ
  /-- (25:1): `∑_{k=1}^n ℋ_k(τ₁, …, τₙ) ≡ 0`. -/
  zero_sum : ∀ τ, ∑ k, H τ k = 0

end TheoryOfGames.CharFun


