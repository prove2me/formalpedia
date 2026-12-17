-- Prove2me | Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame
-- name    : DuelingMultiPieces_RepeatedGame
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:39:59.965112+00:00
-- url     : https://prove2.me/theorems/1f970eab-62e6-5566-8168-7f388976a68f
-- title:
--   The repeated game: pure strategies, played history, utilities, regrets, myopic Bob
-- statement:
--   Over horizon $T$, rounds $t=0,\dots,T-1$. A pure strategy of Alice maps the horizon and the history of past (action, Bob's bin) pairs to her next action; a pure strategy of Bob maps the horizon, the history and Alice's current action to a bin (p. 9). The pair plays a unique history; in round $t$ Bob takes bin $b_t$ and Alice receives the other one.
--
--   - Alice's utility $u^t_A=V_A(Z^t_{\bar b_t})$, Bob's $u^t_B=V_B(Z^t_{b_t})$.
--   - Alice's Stackelberg regret (1): $\mathrm{Reg}_A=\sum_{t<T}(u^*_A-u^t_A)$ with $u^*_A$ the Stackelberg value of the game ($u^*_A(k)$ or $u^*_A(\infty)$).
--   - Bob's regret (2): $\mathrm{Reg}_B=\sum_{t<T}(\max(V_B(Z^t_0),V_B(Z^t_1))-u^t_B)$.
--   - Bob is **myopic** for $v_B$ if he always takes a bin he weakly prefers (p. 4).
--
--   **Formalization Note** Alice's dependence on her density is expressed by the quantifiers of each theorem (upper bounds quantify over maps from densities to strategies; lower bounds fix $v_A$ before the strategy). Regrets are evaluated on the history the pair plays (p. 4).
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Section 3 (pp. 3–4) and Section 5 (pp. 8–9)

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model

namespace DuelingMultiPieces

/-!
# The repeated game: pure strategies, the played history, utilities and regrets

Brânzei and Phillips, *Dueling over Multiple Pieces of Dessert*, arXiv:2602.11486v1: repeated
cake cutting (p. 3), Stackelberg regret (1) and Bob's regret (2) (pp. 3–4), myopic Bob (p. 4),
history, strategies, rewards and utilities (Section 5, pp. 8–9).

**Formalization Note.**
* Rounds are numbered `t = 0, 1, …, T - 1` (the paper's `1, …, T`). A history prefix is the list
  of the past rounds' pairs (Alice's action, Bob's bin).
* A pure strategy of Alice (p. 9) maps the horizon `T` and the history of past actions and Bob's
  past choices to her next action. Its dependence on her valuation `v_A` is expressed by
  quantifying over `S_A : (ℝ → ℝ) → AliceStrategy G` in the upper bounds (`S_A v_A`), and by fixing
  `v_A` before `S_A` in the lower bounds.
* A pure strategy of Bob (p. 9) maps the horizon `T`, the history prefix and Alice's current
  action to the bin he takes. Dependence on `v_B` is expressed by the order of the quantifiers.
* `history G SA SB T t` is the list of the first `t` rounds played by the pair at horizon `T`;
  `aliceAct`, `bobBin` are round `t`'s moves. Alice receives the bin Bob does not take.
* `regA G vA vB SA SB T = ∑_{t<T} (u*_A − u^t_A)` with `u*_A = stackValue G vA vB`
  (`u*_A(k)` in the k-cut game, `u*_A(∞)` in the measurable-cut game), eq. (1).
* `regB G vB SA SB T = ∑_{t<T} (max(V_B(Z_0^t), V_B(Z_1^t)) − u^t_B)`, eq. (2).
  Both are evaluated on the unique `T`-round history the deterministic pair plays (p. 4: "for all
  T-round histories H consistent with (S_A, S_B)").
* `IsMyopic G vB SB`: in every situation Bob takes a bin he weakly prefers (p. 4, "chooses his
  preferred piece in every round"); ties may be broken arbitrarily.
-/

open MeasureTheory Set

/-- A pure strategy of Alice: horizon and history prefix ↦ next action. -/
def AliceStrategy (G : CakeGame) : Type :=
  ℕ → List (G.Act × Fin 2) → G.Act

/-- A pure strategy of Bob: horizon, history prefix and Alice's current action ↦ chosen bin. -/
def BobStrategy (G : CakeGame) : Type :=
  ℕ → List (G.Act × Fin 2) → G.Act → Fin 2

/-- The list of the first `t` rounds (Alice's action, Bob's bin) played by `(SA, SB)` at horizon
`T`. -/
def history (G : CakeGame) (SA : AliceStrategy G) (SB : BobStrategy G) (T : ℕ) :
    ℕ → List (G.Act × Fin 2)
  | 0 => []
  | t + 1 =>
    let h := history G SA SB T t
    h ++ [(SA T h, SB T h (SA T h))]

/-- Alice's action in round `t` (rounds numbered from `0`). -/
def aliceAct (G : CakeGame) (SA : AliceStrategy G) (SB : BobStrategy G) (T t : ℕ) : G.Act :=
  SA T (history G SA SB T t)

/-- Bob's bin in round `t`. -/
def bobBin (G : CakeGame) (SA : AliceStrategy G) (SB : BobStrategy G) (T t : ℕ) : Fin 2 :=
  SB T (history G SA SB T t) (aliceAct G SA SB T t)

/-- Alice's utility `u^t_A` in round `t`: her value of the bin Bob leaves her. -/
noncomputable def aliceUtil (G : CakeGame) (vA : ℝ → ℝ) (SA : AliceStrategy G)
    (SB : BobStrategy G) (T t : ℕ) : ℝ :=
  pieceValue vA (G.pieces (aliceAct G SA SB T t) (bobBin G SA SB T t).rev)

/-- Bob's utility `u^t_B` in round `t`: his value of the bin he takes. -/
noncomputable def bobUtil (G : CakeGame) (vB : ℝ → ℝ) (SA : AliceStrategy G)
    (SB : BobStrategy G) (T t : ℕ) : ℝ :=
  pieceValue vB (G.pieces (aliceAct G SA SB T t) (bobBin G SA SB T t))

/-- Alice's Stackelberg regret over horizon `T`, eq. (1): `∑_{t<T} (u*_A − u^t_A)`. -/
noncomputable def regA (G : CakeGame) (vA vB : ℝ → ℝ) (SA : AliceStrategy G)
    (SB : BobStrategy G) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (stackValue G vA vB - aliceUtil G vA SA SB T t)

/-- Bob's regret over horizon `T`, eq. (2): `∑_{t<T} (max_j V_B(Z_j^t) − u^t_B)`. -/
noncomputable def regB (G : CakeGame) (vB : ℝ → ℝ) (SA : AliceStrategy G)
    (SB : BobStrategy G) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T,
    (max (pieceValue vB (G.pieces (aliceAct G SA SB T t) 0))
        (pieceValue vB (G.pieces (aliceAct G SA SB T t) 1)) - bobUtil G vB SA SB T t)

/-- A myopic Bob with density `vB` (p. 4): he always takes a bin he weakly prefers. -/
def IsMyopic (G : CakeGame) (vB : ℝ → ℝ) (SB : BobStrategy G) : Prop :=
  ∀ (T : ℕ) (h : List (G.Act × Fin 2)) (a : G.Act),
    pieceValue vB (G.pieces a (SB T h a).rev) ≤ pieceValue vB (G.pieces a (SB T h a))

end DuelingMultiPieces


