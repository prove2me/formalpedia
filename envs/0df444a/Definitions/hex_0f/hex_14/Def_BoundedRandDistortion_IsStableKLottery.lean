-- Prove2me | Definitions.hex_0f.hex_14.Def_BoundedRandDistortion_IsStableKLottery
-- name    : BoundedRandDistortion_IsStableKLottery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:35.693539+00:00
-- url     : https://prove2.me/theorems/0f144498-0f0e-5176-8c8f-da1bcb3d59b5
-- title:
--   Multiset comparison, the $k$-vs-1 Condorcet game and Stable $k$-Lotteries
-- statement:
--   For multisets $A,B$ and a voter $v$, with $x$ the $v$-best candidate in $A\cup B$, $\Pr[A\succ_v B]=n_A(x)/(n_A(x)+n_B(x))$. $D^k$ is $k$ independent draws from $D$. In the $k$-vs-1 Condorcet game (Definition 2.13) Alice's payoff is $\Pr_{v\sim V}[D_A^k\succ_v D_B]$ and Bob's is $\Pr_{v\sim V}[D_B\succ_v D_A^k]$, both computed as finite sums over draw sequences. For $k\ge1$, a Stable $k$-Lottery is the first component of a pure-strategy Nash equilibrium of this game (Definition 2.14). $\Pr_{v\sim V}[a\succ_v D^k]$ is the probability that candidate $a$ beats $k$ draws.
-- source:
--   arXiv:2602.08871v2, Section 2.4.2, Definitions 2.13 and 2.14, PDF p. 13-14

import Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {V C : Type*} [Fintype V] [Fintype C]

/-- `x` is the `v`-most-preferred candidate occurring in the multiset `M`. -/
def IsTopOf (E : Election V C) (v : V) (x : C) (M : Multiset C) : Prop :=
  x ∈ M ∧ ∀ y ∈ M, y ≠ x → E.prefers v x y

/-- `Pr[A ≻_v B] = n_A(x) / (n_A(x) + n_B(x))` where `x` is the `v`-best candidate of `A ∪ B`
(Section 2.4.2, PDF p. 13); the sum over `x` picks out that unique top candidate. -/
def multisetBeats (E : Election V C) (v : V) (A B : Multiset C) : ℝ :=
  ∑ x, if IsTopOf E v x (A + B) then
    (A.count x : ℝ) / ((A.count x : ℝ) + (B.count x : ℝ)) else 0

/-- The multiset `{c_1, …, c_k}` of `k` draws. -/
def drawsMultiset {k : ℕ} (c : Fin k → C) : Multiset C :=
  Multiset.map c Finset.univ.val

/-- Probability `∏_i D(c_i)` of the ordered sequence of independent draws `c`. -/
def drawProb (D : C → ℝ) {k : ℕ} (c : Fin k → C) : ℝ :=
  ∏ i, D (c i)

/-- Alice's payoff `Pr_{v∼V}[D_A^k ≻_v D_B]` in the `k`-vs-1 Condorcet game
(Definition 2.13, PDF p. 13); `D_A^k` is `k` independent draws with replacement. -/
def kvs1PayoffA (E : Election V C) (k : ℕ) (DA DB : C → ℝ) : ℝ :=
  (∑ v, ∑ c : Fin k → C, ∑ b, drawProb DA c * DB b *
    multisetBeats E v (drawsMultiset c) {b}) / (Fintype.card V : ℝ)

/-- Bob's payoff `Pr_{v∼V}[D_B ≻_v D_A^k]` in the `k`-vs-1 Condorcet game. -/
def kvs1PayoffB (E : Election V C) (k : ℕ) (DA DB : C → ℝ) : ℝ :=
  (∑ v, ∑ c : Fin k → C, ∑ b, drawProb DA c * DB b *
    multisetBeats E v {b} (drawsMultiset c)) / (Fintype.card V : ℝ)

/-- Definition 2.14 (PDF p. 13): for `k ∈ ℕ+`, `D` is a Stable `k`-Lottery when it is the first
component of some pure-strategy Nash equilibrium `(D_{k-SL}, D_{k-SDL})` of the `k`-vs-1
Condorcet game (strategies are lotteries). -/
def IsStableKLottery (E : Election V C) (k : ℕ) (D : C → ℝ) : Prop :=
  1 ≤ k ∧ ∃ h : IsLottery D, ∃ DB : LotteryStrategy C,
    IsPureNashEquilibrium (fun a b : LotteryStrategy C => kvs1PayoffA E k a.1 b.1)
      (fun a b : LotteryStrategy C => kvs1PayoffB E k a.1 b.1) ⟨D, h⟩ DB

/-- `Pr_{v∼V}[a ≻_v D^k]`, the probability that candidate `a` beats `k` independent draws
from `D` (Definition 3.2, PDF p. 15). -/
def probBeatsDraws (E : Election V C) (k : ℕ) (a : C) (D : C → ℝ) : ℝ :=
  (∑ v, ∑ c : Fin k → C, drawProb D c * multisetBeats E v {a} (drawsMultiset c)) /
    (Fintype.card V : ℝ)

end BoundedRandDistortion


