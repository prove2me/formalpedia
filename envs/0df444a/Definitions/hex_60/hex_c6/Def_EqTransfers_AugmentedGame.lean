-- Prove2me | Definitions.hex_60.hex_c6.Def_EqTransfers_AugmentedGame
-- name    : EqTransfers_AugmentedGame
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:03:13.928551+00:00
-- url     : https://prove2.me/theorems/60c61071-f2e6-50d2-8e6f-53530aab7272
-- title:
--   The Augmented Game, its Nash equilibria, its agent normal form and the Section 4.3 completion
-- statement:
--   The Augmented Game (Definition 4.1, Figure 2) for a prescribed profile $\pi$:
--
--   1. **Stage 1.** Each player $i$ chooses payments $v_j\ge0$ to every $j\ne i$.
--   2. **Stage 2.** Having observed the whole Stage-1 profile $q$, each player $i$ chooses a mixed strategy $\mathrm{cont}_i(q)$.
--   3. **Payoff.** Player $i$ receives $\mathbb E_{a\sim\sigma}[U_i(a)]-\sum_{j\ne i}q_{i\to j}[\sigma_j=\pi_j]+\sum_{j\ne i}q_{j\to i}[\sigma_i=\pi_i]$ at Stage-2 profile $\sigma$: a payment is executed iff its recipient plays its prescribed strategy.
--   4. **NE of the Augmented Game.** $(\pi,p)$ is supported as a Nash equilibrium by $\mathrm{cont}$ if $\mathrm{cont}(p)=\pi$ and no player gains by jointly changing its Stage-1 vector and its whole Stage-2 map.
--   5. **Agent normal form** (p. 6). One agent per Stage-1 decision and one per Stage-2 decision at each history, each with its player's payoff. In a Nash equilibrium no single agent gains by a unilateral change.
--   6. **Section 4.3 completion.** After a unilateral Stage-1 change by $i$, let $S_i$ be the recipients whose payment was reduced. The players of $S_i$ play a joint pure action minimizing $\mathbb E_{a\sim\pi}[U_i(\hat a_{S_i},a_{-S_i})]$, and everybody else follows $\pi$.
--   7. `table3Utility`: the game of Table 3 (p. 29), with $(C,C)\mapsto(0.6,0.6)$, $(C,D)\mapsto(0.4,0.55)$, $(D,C)\mapsto(1,0)$ and $(D,D)\mapsto(0.5,0.5)$.
--
--   **Formalization Note** This is the reading of Definition 4.1, Figure 2 and Section 4.3, which describe the game in prose. A Stage-1 vector is a function `Fin N → ℝ` whose own-index coordinate is a dummy with no effect on payoffs. Histories with two or more Stage-1 deviators are left unconstrained by the completion; a unilateral deviation never reaches them.
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Definition 4.1 and Figure 2, p. 7; agent normal form, p. 6; Section 4.3, p. 9; Table 3, p. 29

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE

namespace EqTransfers

/-!
# The Augmented Game, its Nash equilibria, its agent normal form and the Section 4.3 completion

Liu, Farina and Ozdaglar, *Equilibrium with Internal Transfers*, arXiv:2606.20960v1,
Definition 4.1 and pp. 6–10 (agent normal form, p. 6; Figure 2, p. 7; Section 4.3, p. 9);
Table 3 (p. 29).

**Formalization Note (reading of Definition 4.1, Figure 2 and Section 4.3).**
* Stage 1: each player `i` simultaneously chooses a payment vector `v = (v_j)_{j≠i}` with
  `v_j ≥ 0` (`IsStage1Choice i v`, a function `Fin N → ℝ` whose diagonal entry `v_i` is a dummy
  coordinate with no effect on payoffs). The Stage-1 profile is `q : Fin N → Fin N → ℝ`
  (`q i = ` player `i`'s vector).
* Stage 2: having observed the whole Stage-1 profile `q`, every player `i` chooses a mixed
  strategy `cont i q ∈ Δ_{A_i}`; a continuation `cont` is valid if every `cont i q` is a lottery.
* The prescribed profile `π` is part of the plan: the payment `q_{i→j}` is executed iff `j`
  does not deviate, i.e. `j`'s Stage-2 strategy equals `π_j`. Player `i`'s payoff at Stage-2
  profile `σ` is `augPayoff u π q σ i = E_{a∼σ}[U_i(a)] − ∑_{j≠i} q_{i→j}[σ_j = π_j]
  + ∑_{j≠i} q_{j→i}[σ_i = π_i]` (p. 7).
* `(π, p)` is supported as a Nash equilibrium of the Augmented Game (`IsAugmentedNE`) by a
  valid continuation `cont` when `cont i p = π_i` for every `i` (on path the players play `π`) and
  no player gains by any joint change of its Stage-1 vector and its whole Stage-2 strategy map.
* Agent normal form (p. 6): one agent for player `i`'s Stage-1 decision and one agent for player
  `i`'s Stage-2 decision at every Stage-1 history `h`; every agent of `i` receives player `i`'s
  payoff. `IsAgentNormalFormNE` asks that no single agent gains by a unilateral deviation: a
  Stage-1 agent changes `q i` (the Stage-2 agents keep their maps), a Stage-2 agent of `i` at
  history `h` changes only `cont i h`.
* `IsSection43Completion u π p cont` is the continuation of Section 4.3 (p. 9): after player `i`
  unilaterally changes its Stage-1 vector to `v`, with `S_i = {j ≠ i : v_j < p_{i→j}}` the
  recipients whose payments were reduced, the players of `S_i` play a joint pure action
  minimizing `E_{a∼π}[U_i(â_{S_i}, a_{-S_i})]` and everybody else follows `π` (in particular, on
  path and after a pure increase, `S_i = ∅` and everybody follows `π`). Histories in which two or
  more players changed their vectors are unconstrained.
* `table3Utility` is the game of Table 3 (p. 29): players `0` (row) and `1` (column), actions
  `0 = C`, `1 = D`; payoffs `(C,C) ↦ (0.6, 0.6)`, `(C,D) ↦ (0.4, 0.55)`, `(D,C) ↦ (1, 0)`,
  `(D,D) ↦ (0.5, 0.5)`.
-/

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- A Stage-1 choice of player `i`: a payment `v_j ≥ 0` to every `j ≠ i` (Definition 4.1). -/
def IsStage1Choice (i : Fin N) (v : Fin N → ℝ) : Prop :=
  ∀ j, j ≠ i → 0 ≤ v j

/-- A valid Stage-2 continuation: every player's Stage-2 choice at every Stage-1 history is a
mixed strategy. -/
def IsContinuation (cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ) : Prop :=
  ∀ i q, AGT.IsLottery (cont i q)

open Classical in
/-- Player `i`'s payoff in the Augmented Game when the Stage-1 profile is `q`, the prescribed
profile is `π` and the Stage-2 profile is `σ`: payments are executed iff the recipient plays its
prescribed strategy (p. 7). -/
noncomputable def augPayoff (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (q : Fin N → Fin N → ℝ) (σ : ∀ i, S i → ℝ) (i : Fin N) : ℝ :=
  AGT.expectedPayoff u σ i
    - ∑ j ∈ univ.erase i, (if σ j = π j then q i j else 0)
    + ∑ j ∈ univ.erase i, (if σ i = π i then q j i else 0)

/-- The Stage-2 profile played after the Stage-1 profile `q` under the continuation `cont`. -/
def stage2Play (cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ) (q : Fin N → Fin N → ℝ) :
    ∀ i, S i → ℝ :=
  fun k => cont k q

/-- `(π, p)` is supported as a Nash equilibrium of the Augmented Game by the continuation
`cont`: on path everybody plays `π`, and no player gains by jointly changing its Stage-1 vector
and its Stage-2 strategy map. -/
def IsAugmentedNE (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (p : Fin N → Fin N → ℝ)
    (cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ) : Prop :=
  (∀ i, IsStage1Choice i (p i)) ∧ IsContinuation cont ∧ (∀ i, cont i p = π i) ∧
    ∀ i (v : Fin N → ℝ) (ci : (Fin N → Fin N → ℝ) → S i → ℝ),
      IsStage1Choice i v → (∀ h, AGT.IsLottery (ci h)) →
        augPayoff u π (Function.update p i v)
            (stage2Play (Function.update cont i ci) (Function.update p i v)) i ≤
          augPayoff u π p (stage2Play cont p) i

/-- `(p, cont)` is a Nash equilibrium of the agent normal form of the Augmented Game (p. 6):
no Stage-1 agent and no Stage-2 agent (at any history `h`) of any player gains by a unilateral
deviation; every agent of player `i` receives player `i`'s payoff. -/
def IsAgentNormalFormNE (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (p : Fin N → Fin N → ℝ) (cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ) : Prop :=
  (∀ i, IsStage1Choice i (p i)) ∧ IsContinuation cont ∧
    (∀ i (v : Fin N → ℝ), IsStage1Choice i v →
      augPayoff u π (Function.update p i v) (stage2Play cont (Function.update p i v)) i ≤
        augPayoff u π p (stage2Play cont p) i) ∧
    (∀ i (h : Fin N → Fin N → ℝ) (τ : S i → ℝ), AGT.IsLottery τ →
      augPayoff u π p (stage2Play (Function.update cont i (Function.update (cont i) h τ)) p) i ≤
        augPayoff u π p (stage2Play cont p) i)

/-- The continuation of Section 4.3 (p. 9) for the plan `(π, p)`: after any unilateral Stage-1
change of player `i` to `v`, the recipients `S_i = {j ≠ i : v_j < p_{i→j}}` whose payments were
reduced play a joint pure action `b` minimizing `E_{a∼π}[U_i(b_{S_i}, a_{-S_i})]`, and every
other player follows `π`. -/
def IsSection43Completion (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (p : Fin N → Fin N → ℝ) (cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ) : Prop :=
  IsContinuation cont ∧
    ∀ i (v : Fin N → ℝ), IsStage1Choice i v →
      ∃ b : (∀ j, S j),
        (∀ b' : (∀ j, S j),
          AGT.expectedPayoff u (devProfile π ((univ.erase i).filter (fun j => v j < p i j)) b) i ≤
            AGT.expectedPayoff u
              (devProfile π ((univ.erase i).filter (fun j => v j < p i j)) b') i) ∧
        ∀ k, cont k (Function.update p i v) =
          devProfile π ((univ.erase i).filter (fun j => v j < p i j)) b k

/-- The two-player game of Table 3 (p. 29): player `0` is the row player, player `1` the column
player, action `0` is Cooperate and `1` is Defect. -/
noncomputable def table3Utility : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
  fun i s =>
    if i = 0 then (![![3 / 5, 2 / 5], ![1, 1 / 2]] : Fin 2 → Fin 2 → ℝ) (s 0) (s 1)
    else (![![3 / 5, 11 / 20], ![0, 1 / 2]] : Fin 2 → Fin 2 → ℝ) (s 0) (s 1)

end EqTransfers


