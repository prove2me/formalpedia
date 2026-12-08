-- Prove2me | Definitions.hex_62.hex_b3.Def_EisertEntQIT_QuantumGames_GameTheory
-- name    : EisertEntQIT_QuantumGames_GameTheory
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:40.865233+00:00
-- url     : https://prove2.me/theorems/62b3a376-c7ce-59a1-817b-1ccd7043d219
-- title:
--   Section 6.3, Eqs. (6.4)-(6.7), (6.38)-(6.39) — Nash equilibrium, dominant strategies, Pareto optimality, equivalent strategies and mixed strategies of a two-player game
-- statement:
--   A two-player game is given by strategy sets $S_A\subseteq\alpha$ (Alice), $S_B\subseteq\beta$ (Bob) and real pay-off functions $P_A,P_B:\alpha\times\beta\to\mathbb R$ (for the quantum games of Chapter 6, $\alpha=\beta$ is the set of operators implementing the quantum strategies).
--
--   * **Nash equilibrium** (6.6)-(6.7): $(\mathcal E_A,\mathcal E_B)\in S_A\times S_B$ with $P_A(\mathcal E_A,\mathcal E_B)\ge P_A(\mathcal E_A',\mathcal E_B)$ and $P_B(\mathcal E_A,\mathcal E_B)\ge P_B(\mathcal E_A,\mathcal E_B')$ for all $\mathcal E_A'\in S_A$, $\mathcal E_B'\in S_B$. This is the published two-player `IsPureNash` applied to the game restricted to $S_A\times S_B$.
--   * **Dominant strategy** (6.5): $\mathcal E_A\in S_A$ with $P_A(\mathcal E_A,\mathcal E_B')\ge P_A(\mathcal E_A',\mathcal E_B')$ for all $\mathcal E_A'\in S_A$, $\mathcal E_B'\in S_B$; analogously for Bob. An **equilibrium in dominant strategies** is a pair of dominant strategies.
--   * **Pareto optimal** pair: $(\mathcal E_A,\mathcal E_B)\in S_A\times S_B$ such that no $(\mathcal E_A',\mathcal E_B')\in S_A\times S_B$ gives both players at least their pay-off and one of them strictly more.
--   * **Equivalent strategies** (6.4): $\mathcal E_A\sim\mathcal E_A'$ if $P_A(\mathcal E_A,\mathcal E_B)=P_A(\mathcal E_A',\mathcal E_B)$ and $P_B(\mathcal E_A,\mathcal E_B)=P_B(\mathcal E_A',\mathcal E_B)$ for all $\mathcal E_B\in S_B$; Bob's strategies are identified accordingly.
--   * **Mixed strategy** over a set $S$ (6.38)-(6.39): finitely many pure strategies of $S$ chosen with probabilities $p^{(i)}\in[0,1]$, $\sum_ip^{(i)}=1$ (stored as a finitely supported weight function; a strategy listed twice has its probabilities added).
--
--   **Formalization Note** The second equation of (6.4) is printed $P_B(\mathcal E_A,\mathcal E_B)=P_A(\mathcal E_A',\mathcal E_B)$; the following sentence ("the same expected pay-off for both players") fixes the reading $P_B(\mathcal E_A',\mathcal E_B)$, which is used. Pareto optimality and the other notions are defined for two players directly; the published multi-player `HarmonicGames.Pareto.IsParetoOptimal` is not yet public.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Section 6.3, Eqs. (6.4)-(6.7), p. 107; Eqs. (6.38)-(6.39), pp. 112-113

import Mathlib
import Definitions.hex_e1.hex_8c.Def_CompetingChains_Cournot_TwoPlayerGame

namespace EisertEntQIT.QuantumGames

/-!
# Two-player games: Nash equilibria, dominant strategies, Pareto optimality, equivalent and
mixed strategies

J. Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Section 6.3,
p. 107 (Eqs. (6.4)-(6.7)) and p. 112-113 (Eqs. (6.38)-(6.39)).

A two-player game is given by strategy sets `SA ⊆ α` (Alice) and `SB ⊆ β` (Bob) and real pay-off
functions `PA PB : α → β → ℝ`. The quantum games of Chapter 6 instantiate `α = β` with the
operators implementing the quantum strategies; the notions below do not depend on that.
-/

variable {α β : Type*}

/-- **Nash equilibrium**, Eqs. (6.6)-(6.7), p. 107: `a ∈ SA`, `b ∈ SB`, and
`PA a b ≥ PA a' b` for all `a' ∈ SA`, `PB a b ≥ PB a b'` for all `b' ∈ SB`.
It is the published `CompetingChains.Cournot.IsPureNash` of the game restricted to the strategy
sets (the subtypes `SA`, `SB`). -/
def IsNashEquilibrium (SA : Set α) (SB : Set β) (PA PB : α → β → ℝ) (a : α) (b : β) : Prop :=
  ∃ (ha : a ∈ SA) (hb : b ∈ SB),
    CompetingChains.Cournot.IsPureNash (fun (x : SA) (y : SB) => PA x y)
      (fun (x : SA) (y : SB) => PB x y) ⟨a, ha⟩ ⟨b, hb⟩

/-- **Dominant strategy of Alice**, Eq. (6.5), p. 107: `a ∈ SA` and
`PA a b' ≥ PA a' b'` for all `a' ∈ SA`, `b' ∈ SB`. -/
def IsDominantA (SA : Set α) (SB : Set β) (PA : α → β → ℝ) (a : α) : Prop :=
  a ∈ SA ∧ ∀ a' ∈ SA, ∀ b' ∈ SB, PA a' b' ≤ PA a b'

/-- **Dominant strategy of Bob** ("analogously", p. 107): `b ∈ SB` and
`PB a' b ≥ PB a' b'` for all `a' ∈ SA`, `b' ∈ SB`. -/
def IsDominantB (SA : Set α) (SB : Set β) (PB : α → β → ℝ) (b : β) : Prop :=
  b ∈ SB ∧ ∀ a' ∈ SA, ∀ b' ∈ SB, PB a' b' ≤ PB a' b

/-- **Equilibrium in dominant strategies**, p. 107: `a` and `b` are the players' respective
dominant strategies. -/
def IsDominantEquilibrium (SA : Set α) (SB : Set β) (PA PB : α → β → ℝ) (a : α) (b : β) :
    Prop :=
  IsDominantA SA SB PA a ∧ IsDominantB SA SB PB b

/-- **Pareto optimality**, p. 107: `(a, b) ∈ SA × SB` and it is not possible to increase one
player's pay-off without lessening the pay-off of the other player, i.e. there is no
`(a', b') ∈ SA × SB` with `PA a' b' ≥ PA a b`, `PB a' b' ≥ PB a b` and one of the two strict. -/
def IsParetoOptimal (SA : Set α) (SB : Set β) (PA PB : α → β → ℝ) (a : α) (b : β) : Prop :=
  a ∈ SA ∧ b ∈ SB ∧
    ¬ ∃ a' ∈ SA, ∃ b' ∈ SB, PA a b ≤ PA a' b' ∧ PB a b ≤ PB a' b' ∧
      (PA a b < PA a' b' ∨ PB a b < PB a' b')

/-- **Equivalent strategies of Alice**, Eq. (6.4), p. 107: `a` and `a'` yield the same expected
pay-off for both players for all allowed strategies `b ∈ SB` of Bob:
`PA a b = PA a' b` and `PB a b = PB a' b`.

**Formalization Note** The second equation of (6.4) is printed `PB(EA, EB) = PA(E'A, EB)`; the
sentence after it ("the same expected pay-off for both players") fixes the reading `PB(E'A, EB)`. -/
def StrategyEquivA (SB : Set β) (PA PB : α → β → ℝ) (a a' : α) : Prop :=
  ∀ b ∈ SB, PA a b = PA a' b ∧ PB a b = PB a' b

/-- **Equivalent strategies of Bob** ("identified accordingly", p. 107):
`PA a b = PA a b'` and `PB a b = PB a b'` for all `a ∈ SA`. -/
def StrategyEquivB (SA : Set α) (PA PB : α → β → ℝ) (b b' : β) : Prop :=
  ∀ a ∈ SA, PA a b = PA a b' ∧ PB a b = PB a b'

/-- **Mixed strategy** over a set `S` of pure strategies, Eqs. (6.38)-(6.39), pp. 112-113: finitely
many pure strategies of `S` chosen with probabilities `p⁽ⁱ⁾ ∈ [0, 1]` summing to one. It is stored
as a finitely supported weight function; a pure strategy listed twice has its probabilities
added. -/
structure MixedStrategy (S : Set α) where
  /-- the probability `p(x)` with which the pure strategy `x` is chosen -/
  weights : α →₀ ℝ
  nonneg : ∀ x, 0 ≤ weights x
  sum_eq_one : (weights.sum fun _ p => p) = 1
  support_subset : ∀ x ∈ weights.support, x ∈ S

end EisertEntQIT.QuantumGames


