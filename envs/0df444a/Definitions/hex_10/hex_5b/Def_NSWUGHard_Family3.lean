-- Prove2me | Definitions.hex_10.hex_5b.Def_NSWUGHard_Family3
-- name    : NSWUGHard_Family3
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:47.951902+00:00
-- url     : https://prove2.me/theorems/105b70c9-bcf4-5a55-901f-6f63d1768c58
-- title:
--   Problem Instance Family 3 (Appendix A)
-- statement:
--   For a positive integer $q$ with $q+1$ prime: $\eta_q$ is uniform on the $(q+1)^2$ tuples $(a,b,a+b,a+2b,\dots,a+qb)\in[q]_0^{q+2}$ (arithmetic modulo $q+1$); $\eta'_{(q,\varepsilon)}=(1-\varepsilon)\eta_q+\varepsilon\mu$ with $\mu$ uniform on $[q]_0^{q+2}$; $p_{(q,\varepsilon)}(x^1,\dots,x^{q+2})=\prod_{i\in[R]}\eta'_{(q,\varepsilon)}(x^1_i,\dots,x^{q+2}_i)$. The instance has $(q+1)^R$ agents indexed by $[q]_0^R$; one small good for every ordered $(q+2)$-tuple of (not necessarily distinct) agents, valued $p_{(q,\varepsilon)}$ of the tuple by its agents (once each) and $0$ by the others; and $q(q+1)^{R-1}$ large goods valued $1/\varepsilon$ by every agent. $f_X(x)=1$ iff $x$ receives a large good in $X$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Appendix A, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_2f.hex_d4.Def_NSWUGHard_Allocation

noncomputable section
open Classical

namespace NSWUGHard

/-- **The distribution `η_q`** (arXiv:2605.27098v2, Appendix A, p. 26): uniform on the `(q+1)²`
tuples `(a, b, a + b, a + 2b, …, a + qb) ∈ [q]_0^{q+2}`, arithmetic modulo `q + 1`. Coordinate
`0` is `a`, coordinate `1` is `b`, and coordinate `k ≥ 2` is `a + (k − 1)b mod (q + 1)`. -/
def etaQ (q : ℕ) (w : Fin (q + 2) → Fin (q + 1)) : ℝ :=
  if ∀ k : Fin (q + 2), 2 ≤ (k : ℕ) →
      ((w k : ℕ)) = ((w 0 : ℕ) + ((k : ℕ) - 1) * (w 1 : ℕ)) % (q + 1)
  then 1 / ((q : ℝ) + 1) ^ 2 else 0

/-- `η'_{(q,ε)} = (1 − ε)η_q + εμ`, `μ` uniform on `[q]_0^{q+2}` (p. 26). -/
def etaPrimeQ (q : ℕ) (ε : ℝ) (w : Fin (q + 2) → Fin (q + 1)) : ℝ :=
  (1 - ε) * etaQ q w + ε * (1 / ((q : ℝ) + 1) ^ (q + 2))

/-- `p_{(q,ε)}(x¹, …, x^{q+2}) = Π_{i∈[R]} η'_{(q,ε)}(x¹_i, …, x^{q+2}_i)` (p. 26). -/
def pQ (q R : ℕ) (ε : ℝ) (x : Fin (q + 2) → Fin R → Fin (q + 1)) : ℝ :=
  ∏ i : Fin R, etaPrimeQ q ε (fun t => x t i)

/-- Agents of Problem Instance Family 3: one per element of `[q]_0^R`. -/
abbrev AgentQ (q R : ℕ) : Type := Fin R → Fin (q + 1)

/-- Goods of Problem Instance Family 3: one small good per ordered `(q+2)`-tuple of (not
necessarily distinct) agents, and `q·(q+1)^{R−1}` large goods. -/
abbrev GoodQ (q R : ℕ) : Type := (Fin (q + 2) → AgentQ q R) ⊕ Fin (q * (q + 1) ^ (R - 1))

/-- **Problem Instance Family 3** (p. 26): the small good of `(x¹, …, x^{q+2})` is valued at
`p_{(q,ε)}(x¹, …, x^{q+2})` by the agents of the tuple (once each) and `0` by the others; every
large good is valued at `1/ε` by every agent. -/
def famQVal (q R : ℕ) (ε : ℝ) (u : AgentQ q R) : GoodQ q R → ℝ
  | Sum.inl t => if ∃ j, t j = u then pQ q R ε t else 0
  | Sum.inr _ => 1 / ε

/-- The agents who receive at least one large good in `X`. -/
def largeRecipientsQ {q R : ℕ} (X : Allocation (AgentQ q R) (GoodQ q R)) : Finset (AgentQ q R) :=
  Finset.univ.filter (fun u => ∃ k, X (Sum.inr k) = some u)

/-- `f_X : [q]_0^R → {0,1}`, `f_X(x) = 1` iff `x` receives a large good in `X` (p. 26). -/
def fXQ {q R : ℕ} (X : Allocation (AgentQ q R) (GoodQ q R)) : AgentQ q R → ℝ :=
  fun x => if x ∈ largeRecipientsQ X then 1 else 0

end NSWUGHard


