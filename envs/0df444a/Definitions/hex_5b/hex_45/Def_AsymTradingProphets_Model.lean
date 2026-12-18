-- Prove2me | Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model
-- name    : AsymTradingProphets_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:49.203689+00:00
-- url     : https://prove2.me/theorems/5b459c8e-1f11-585e-86de-33e2bc0ebe65
-- title:
--   Section 1.1 — ATP instances, price tuples with b ∈ ℝ ∪ {+∞}, online algorithms and the pathwise offline optimum
-- statement:
--   An ATP instance has $T$ requests, capacity $B\ge1$, initial inventory $B_0\in[0,B]$ and for each request $t$ a known distribution $D_t$ of its price tuple $(b_t,s_t)$ with $b_t\in\mathbb R\cup\{+\infty\}$ (buying impossible when $b_t=+\infty$) and $s_t\in\mathbb R$; the tuples are independent and $b_t,s_t$ may be correlated. On each request the decision maker buys one copy at $b_t$ (if it holds at most $B-1$ copies), sells one at $s_t$ (if it holds at least one), or skips. Profit is revenue minus cost; leftover inventory is worthless. $\mathrm{OPT}(x)$ is the maximum profit over all feasible action sequences on the realization $x$, and $\mathbb E[\mathrm{OPT}]$ its expectation. An online algorithm draws a private seed and then acts on the past and current tuples and its inventory; its expected profit is taken over the seed and the requests. A *half start* runs the algorithm from inventory 1 or 0 with probability 1/2 each (used for unit-capacity sub-algorithms that keep the initial copy w.p. 1/2).
--
--   **Formalization Note.** Lean's request index $t$ : `Fin T` is the paper's request $t+1$. An unavailable action is executed as a skip, so every action sequence becomes a feasible one with the same profit and $\mathrm{OPT}$ is a maximum over all sequences. The standing conventions $T\ge B_0$, $B\le B_0+T$ (p. 3, "only for simplicity") are not part of the structure.
-- source:
--   arXiv:2607.01516v1, Section 1.1, p. 3 (and p. 2)

import Mathlib

set_option autoImplicit false

open MeasureTheory
open Classical

namespace AsymTradingProphets

/-! The Asymmetric Trading Prophets (ATP) model, arXiv:2607.01516v1, Section 1.1, p. 3 (and p. 2).

A request is a price tuple `(b, s)`: buying one copy costs `b ∈ ℝ ∪ {+∞}` (`b = ⊤` means that
no purchase is possible, e.g. the tuples `(+∞, 0)` of Section 2 and `(+∞, 2)` of Theorem 1.1),
selling one copy earns `s ∈ ℝ`. The signs of the prices are not restricted. -/

/-- A price tuple `(b, s)`: `b : WithTop ℝ` is the buying price (`⊤` = `+∞`, buying impossible),
`s : ℝ` the selling price. `WithTop ℝ` carries the Borel σ-algebra of its order topology. -/
abbrev PriceTuple := WithTop ℝ × ℝ

/-- The three actions a decision maker can take on a request (p. 3): buy one copy, sell one
copy, or skip. -/
inductive Action
  | buy
  | sell
  | skip
  deriving DecidableEq, Inhabited

instance : Fintype Action :=
  ⟨{Action.buy, Action.sell, Action.skip}, fun a => by cases a <;> simp⟩

/-- An ATP instance (p. 3): `T` requests, capacity `B ≥ 1`, initial inventory `B0 ∈ [0, B]`, and
for each request `t` a publicly known distribution `D t` of its price tuple. Lean's request index
`t : Fin T` is the paper's request `t + 1 ∈ [T]`. The tuples are drawn independently
(`Instance.law`); `b_t` and `s_t` may be arbitrarily correlated under `D t`. -/
structure Instance where
  /-- number of requests -/
  T : ℕ
  /-- capacity `B` -/
  B : ℕ
  /-- initial inventory `B0` -/
  B0 : ℕ
  /-- `D t`: the distribution of the price tuple of request `t + 1` -/
  D : Fin T → ProbabilityMeasure PriceTuple
  one_le_B : 1 ≤ B
  B0_le_B : B0 ≤ B

namespace Instance

/-- The joint law of all price tuples: the requests are independent, request `t` has law `D t`. -/
noncomputable def law (I : Instance) : Measure (Fin I.T → PriceTuple) :=
  Measure.pi fun t => (I.D t : Measure PriceTuple)

end Instance

/-- Result of applying action `a` to the request with tuple `p` from inventory `inv` and profit
`profit`, with capacity `B` (p. 3): a buy needs at most `B - 1` copies and a finite buying price
and pays `b`; a sell needs at least one copy and earns `s`; an action that is not available is
replaced by a skip (so every action sequence the model allows is executed unchanged). -/
noncomputable def applyAction (B : ℕ) (p : PriceTuple) (a : Action) (inv : ℕ) (profit : ℝ) :
    ℕ × ℝ :=
  match a with
  | .buy => if inv < B ∧ p.1 ≠ ⊤ then (inv + 1, profit - p.1.untopD 0) else (inv, profit)
  | .sell => if 0 < inv then (inv - 1, profit + p.2) else (inv, profit)
  | .skip => (inv, profit)

/-- A (deterministic) decision rule: given the list of price tuples seen so far (requests
`1, …, t` in arrival order, the last one being the current request `t`) and the current
inventory, choose an action. Past actions are functions of these data, so the rule may depend on
them. -/
abbrev Policy := List PriceTuple → ℕ → Action

/-- State of a run after some requests: the tuples seen so far, the inventory, the profit. -/
structure RunState where
  hist : List PriceTuple
  inv : ℕ
  profit : ℝ

/-- Process one request with tuple `p` under rule `π` and capacity `B`. -/
noncomputable def step (B : ℕ) (π : Policy) (st : RunState) (p : PriceTuple) : RunState :=
  let h := st.hist ++ [p]
  let r := applyAction B p (π h st.inv) st.inv st.profit
  ⟨h, r.1, r.2⟩

/-- Run rule `π` with capacity `B` from initial inventory `I0` on the requests `ps` (in order).
Leftover inventory is worth nothing: the profit is sales revenue minus purchase cost. -/
noncomputable def runFrom (B : ℕ) (π : Policy) (I0 : ℕ) (ps : List PriceTuple) : RunState :=
  ps.foldl (step B π) ⟨[], I0, 0⟩

/-- The open-loop rule that plays the fixed action sequence `a` (action `a t` on the paper's
request `t + 1`). -/
def openLoop {T : ℕ} (a : Fin T → Action) : Policy :=
  fun h _ => if hlt : h.length - 1 < T then a ⟨h.length - 1, hlt⟩ else .skip

namespace Instance

/-- Profit of the action sequence `a` on the realization `x` (unavailable actions skipped, which
turns every sequence into a feasible one with the same profit). -/
noncomputable def offlineProfit (I : Instance) (x : Fin I.T → PriceTuple) (a : Fin I.T → Action) :
    ℝ :=
  (runFrom I.B (openLoop a) I.B0 (List.ofFn x)).profit

/-- The optimal offline profit on the realization `x` (p. 3): the maximum profit over all
feasible action sequences, chosen knowing every tuple of `x`; it is pathwise, does not reorder
the requests, and respects the capacity at every time. -/
noncomputable def OPT (I : Instance) (x : Fin I.T → PriceTuple) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (I.offlineProfit x)

/-- The expected profit `E[OPT]` of the optimal offline algorithm. -/
noncomputable def expectedOPT (I : Instance) : ℝ :=
  ∫ x, I.OPT x ∂I.law

end Instance

/-- A randomized online algorithm (p. 3): it draws its private randomness `ω ∼ ν` (independent of
the requests) on an arbitrary probability space, and then acts by the decision rule `act ω`,
which sees the past and current tuples and its current inventory (hence also its past actions),
but no future tuple. It is chosen knowing the instance, i.e. the distributions `D_t`. -/
structure OnlineAlgorithm where
  /-- the space of the algorithm's random seed -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- the law of the random seed -/
  ν : Measure Ω
  [prob : IsProbabilityMeasure ν]
  /-- the decision rule given the seed -/
  act : Ω → Policy

attribute [instance] OnlineAlgorithm.mΩ OnlineAlgorithm.prob

namespace OnlineAlgorithm

/-- Joint law of the seed and the requests (independent). -/
noncomputable def jointLaw (A : OnlineAlgorithm) (I : Instance) : Measure (A.Ω × (Fin I.T → PriceTuple)) :=
  A.ν.prod I.law

/-- Profit of the algorithm on instance `I` when it starts with inventory `I0`. -/
noncomputable def profitFrom (A : OnlineAlgorithm) (I : Instance) (I0 : ℕ)
    (ω : A.Ω × (Fin I.T → PriceTuple)) : ℝ :=
  (runFrom I.B (A.act ω.1) I0 (List.ofFn ω.2)).profit

/-- Inventory of the algorithm after servicing the first `t` requests, from initial inventory `I0`. -/
noncomputable def invAfter (A : OnlineAlgorithm) (I : Instance) (I0 : ℕ) (t : ℕ)
    (ω : A.Ω × (Fin I.T → PriceTuple)) : ℕ :=
  (runFrom I.B (A.act ω.1) I0 ((List.ofFn ω.2).take t)).inv

/-- Expected profit from initial inventory `I0`. -/
noncomputable def expectedProfitFrom (A : OnlineAlgorithm) (I : Instance) (I0 : ℕ) : ℝ :=
  ∫ ω, A.profitFrom I I0 ω ∂A.jointLaw I

/-- The expected profit `E[ALG]` of the algorithm on `I` (initial inventory `I.B0`). -/
noncomputable def expectedProfit (A : OnlineAlgorithm) (I : Instance) : ℝ :=
  A.expectedProfitFrom I I.B0

/-- The profit from initial inventory `I0` is integrable (its expectation exists). -/
def IntegrableFrom (A : OnlineAlgorithm) (I : Instance) (I0 : ℕ) : Prop :=
  Integrable (A.profitFrom I I0) (A.jointLaw I)

/-- Unit-capacity runs that hold the copy with probability exactly `1/2` at the start (the
initial copy is kept with probability `1/2` and discarded otherwise, independently of everything
else, as in the proofs of Corollary 2.4 and Lemma 3.5): the expected profit. -/
noncomputable def halfStartProfit (A : OnlineAlgorithm) (I : Instance) : ℝ :=
  (1 / 2) * A.expectedProfitFrom I 1 + (1 / 2) * A.expectedProfitFrom I 0

/-- For such a half start, the probability of holding one copy after servicing request `t`. -/
noncomputable def halfStartHoldProb (A : OnlineAlgorithm) (I : Instance) (t : ℕ) : ℝ :=
  (1 / 2) * (A.jointLaw I {ω | A.invAfter I 1 t ω = 1}).toReal +
    (1 / 2) * (A.jointLaw I {ω | A.invAfter I 0 t ω = 1}).toReal

end OnlineAlgorithm

end AsymTradingProphets


