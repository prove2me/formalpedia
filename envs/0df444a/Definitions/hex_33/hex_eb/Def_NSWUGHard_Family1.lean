-- Prove2me | Definitions.hex_33.hex_eb.Def_NSWUGHard_Family1
-- name    : NSWUGHard_Family1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:53.742803+00:00
-- url     : https://prove2.me/theorems/33eb8d61-cae8-5dfc-ab31-cf737c257f32
-- title:
--   Problem Instance Family 1 and the function f_X
-- statement:
--   For a positive integer $R$ and $\varepsilon\in(0,1)$: $3^R$ agents, one for each $x\in\{0,1,2\}^R$; for every ordered tuple $(x^1,x^2,x^3,x^4)$ of four, not necessarily distinct, agents one small good valued $p_\varepsilon(x^1,x^2,x^3,x^4)$ by each of the agents $x^1,\dots,x^4$ (once, also by an agent occurring several times in the tuple) and $0$ by every other agent ($(3^R)^4$ small goods); and $2\cdot3^{R-1}$ large goods, each valued $1/\varepsilon$ by every agent. For an allocation $X$, $f_X(x)=1$ if $x$ receives a large good in $X$ and $0$ otherwise.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Problem Instance Family 1, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_2f.hex_d4.Def_NSWUGHard_Allocation
import Definitions.hex_2b.hex_56.Def_NSWUGHard_PEps

noncomputable section
open Classical

namespace NSWUGHard

/-- Agents of Problem Instance Family 1: one per element of `{0, 1, 2}^R`. -/
abbrev Agent1 (R : ℕ) : Type := Fin R → Fin 3

/-- Goods of Problem Instance Family 1 (arXiv:2605.27098v2, p. 11): one small good for every
ordered tuple `(x¹, x², x³, x⁴)` of four, not necessarily distinct, agents (`(3^R)^4` goods), and
`2·3^{R−1}` large goods. -/
abbrev Good1 (R : ℕ) : Type := (Fin 4 → Agent1 R) ⊕ Fin (2 * 3 ^ (R - 1))

/-- **Problem Instance Family 1** (p. 11): the small good of the tuple `(x¹, …, x⁴)` is valued at
`p_ε(x¹, …, x⁴)` by each of the agents `x¹, …, x⁴` (once, also when an agent occurs several times
in the tuple) and at `0` by every other agent; every large good is valued at `1/ε` by every
agent. -/
def fam1Val (R : ℕ) (ε : ℝ) (u : Agent1 R) : Good1 R → ℝ
  | Sum.inl t => if ∃ j, t j = u then pEps R ε t else 0
  | Sum.inr _ => 1 / ε

/-- The agents who receive at least one large good in `X`. -/
def largeRecipients {R : ℕ} (X : Allocation (Agent1 R) (Good1 R)) : Finset (Agent1 R) :=
  Finset.univ.filter (fun u => ∃ k, X (Sum.inr k) = some u)

/-- `f_X : {0,1,2}^R → {0,1}` (p. 11): `f_X(x) = 1` iff `x` receives a large good in `X`
(real-valued, with values `0` and `1`). -/
def fX {R : ℕ} (X : Allocation (Agent1 R) (Good1 R)) : Agent1 R → ℝ :=
  fun x => if x ∈ largeRecipients X then 1 else 0

end NSWUGHard


