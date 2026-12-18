-- Prove2me | Definitions.hex_dc.hex_5c.Def_GeneralSocialAgents_moneyRequestGame
-- name    : GeneralSocialAgents_moneyRequestGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:54.151377+00:00
-- url     : https://prove2.me/theorems/dc5c8fe0-964f-5523-8d40-edf3acdcad75
-- title:
--   The 11-20 money request game (§3.1)
-- statement:
--   The 11-20 money request game of Arad and Rubinstein, as stated in §3.1: each of two players requests an integer amount $a\in\{11,\dots,20\}$ of shekels and receives $a$, plus an additional $20$ shekels if $a$ is exactly one less than the other player's request. The payoff of requesting $a$ against $b$ is $u(a,b)=a+20\cdot[a+1=b]$; player 1 receives $u(a,b)$ and player 2 receives $u(b,a)$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2508.17407v5, §3.1, p. 13 (PDF 14)

import Definitions.hex_6d.hex_8b.Def_GeneralSocialAgents_TwoPlayerGame

/-!
# General Social Agents (arXiv:2508.17407v5): the 11-20 money request game (§3.1, p. 13, PDF 14)

"Each player requests an amount of money. The amount must be (an integer) between 11 and 20
shekels. Each player will receive the amount he requests. A player will receive an additional
amount of 20 shekels if he asks for exactly one shekel less than the other player."
-/

namespace GeneralSocialAgents

/-- A request: an integer number of shekels between 11 and 20 (inclusive). -/
abbrev Request : Type := {a : ℕ // 11 ≤ a ∧ a ≤ 20}

/-- The payoff (in shekels) of requesting `a` when the other player requests `b`:
`a`, plus `20` if `a` is exactly one less than `b`. -/
noncomputable def moneyPayoff (a b : ℕ) : ℝ :=
  (a : ℝ) + if a + 1 = b then 20 else 0

/-- The symmetric two-player 11-20 money request game: player 1 requests `a`, player 2 requests
`b`; player 1 receives `moneyPayoff a b` and player 2 receives `moneyPayoff b a`. -/
noncomputable def moneyRequestGame : TwoPlayerGame Request Request where
  u₁ a b := moneyPayoff a.val b.val
  u₂ a b := moneyPayoff b.val a.val

end GeneralSocialAgents


