-- Prove2me | Definitions.hex_d6.hex_e0.Def_InfoCausalityGW_Protocol
-- name    : InfoCausalityGW_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:06.349502+00:00
-- url     : https://prove2.me/theorems/d6e0d0c1-58ca-50f7-9d02-601c7f8be902
-- title:
--   IC protocols: adaptive strategies (20), deterministic multi-copy and single-copy protocols (19), general randomized protocols, joint laws (61)
-- statement:
--   Alice holds a database $r\in[k]^n$ with an arbitrary law $p(r)$ and $c$ independent boxes $P_1,\dots,P_c$.
--   1. A **deterministic adaptive strategy** (Eq. (20)) maps the chronological list of outcomes obtained so far to the next box and its input; it is valid if along every run the $c$ steps use $c$ distinct boxes. It determines the record $(\ell_i,x_{\ell_i})_i$ and the input given to each box.
--   2. A **deterministic protocol**: Alice's strategy for each $r$, Bob's for each question $s$ and received message $m'\in[d']$, Bob's guess $g=f_G(s,m',\mathbf b)$, and a channel $p(m'|r,\mathbf a)$. Its law for question $s$ is Eq. (61): $p(r)\,p(m'|r,\mathbf a)\prod_jP_j(a_j,b_j|x_j,y_j)$, $x=x(r,\mathbf a)$, $y=y(s,m',\mathbf b)$. Alice's side is the law $p(r)p(m'|r,\mathbf a)\prod_jp_A^{(j)}(a_j|x_j)$ of $(R,\mathbf A,M')$.
--   3. A **deterministic single-copy protocol** (Eq. (19)): $x=f_X(r)$, $y=f_Y(s,m')$, $g=f_G(s,m',b)$ and $p(m'|r,a)$; laws $p(r)p(m'|r,a)P(a,b|f_X(r),f_Y(s,m'))$, the law with a fixed Bob input $y$ (the variable $B_y$), and Alice's law $p(r)p_A(a|f_X(r))p(m'|r,a)$.
--   4. A **general protocol**: Alice uses an independent finite mixture of deterministic strategies, Bob an independent finite mixture of deterministic strategies with guesses; Alice's message is $m=\mathrm{enc}(r,x,\mathbf a)\in[d]$ ($x$ her record), sent through a channel $W(m'|m)$. Its law for question $s$ is the corresponding mixture of (61).
--
--   **Formalization Note** By Kuhn's theorem (perfect recall), independent mixtures of deterministic strategies give the same joint laws as protocols with randomized local maps at every step; a randomized encoder is absorbed into the channel. Measuring every box is no restriction (outcomes can be ignored). Shared randomness is not free: it is a resource (p. 2). Alice's side law equals the marginal of (61) for non-signalling boxes.
-- source:
--   arXiv:2610.06604v1, Sec. II and Fig. 1, p. 2; Sec. III C, Eqs. (19)-(21), pp. 5-6; Eq. (61), p. 10

import Mathlib
import Definitions.hex_a8.hex_5d.Def_InfoCausalityGW_Info
import Definitions.hex_e8.hex_60.Def_InfoCausalityGW_Behavior

/-!
# Information-causality protocols and their joint laws

Pompili and Weilenmann, arXiv:2610.06604v1, Sec. II and Fig. 1 (p. 2), Sec. III C, Eqs. (19)–(21)
(pp. 5–6), Eq. (61) (p. 10), Appendix C (pp. 21–24).

Alice holds a database `r : Fin n → Fin k` with an arbitrary (possibly correlated) law `pR`, and
`c` independent boxes `boxes : Fin c → Behavior IA IB OA OB`. She measures every box once, in an
adaptively chosen order and with adaptively chosen inputs, sends a message through a noisy
channel to Bob, who receives `m' ∈ Fin d'`; for his question `s ∈ Fin n` Bob measures every box
once, adaptively, and outputs a guess `g ∈ Fin k`.

* A **deterministic adaptive strategy** (Eq. (20)) maps the list of outcomes seen so far to the
  next box and its input. Measuring every box is no restriction (a party may ignore outcomes).
* A **deterministic protocol** (Eqs. (19)–(20)) is Alice's strategy for every `r`, Bob's for every
  `(s, m')`, Bob's guess `g = f_G(s, m', b)` and a channel `p(m' | r, a)`; its joint law for
  question `s` is Eq. (61).
* A **general protocol** lets each party randomize: Alice uses an independent finite mixture of
  deterministic strategies, Bob an independent finite mixture of deterministic strategies with
  guesses (by Kuhn's theorem these give exactly the laws of protocols with randomized local maps
  at every step); Alice's message is `m = enc(r, x, a)` with `x` her chronological record of
  (box, input), sent through a channel `W(m' | m)`.
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

open Classical

/-- A deterministic adaptive strategy on `c` boxes: given the chronological list of outcomes
obtained so far, the next box to measure and its input (Eq. (20)). -/
abbrev Strategy (c : ℕ) (I O : Type) : Type := List O → Fin c × I

namespace Strategy

variable {c : ℕ} {I O : Type}

/-- The list of the first `i` outcomes when the strategy is run and box `j` answers `o j`. -/
def hist (σ : Strategy c I O) (o : Fin c → O) : ℕ → List O
  | 0 => []
  | i + 1 => hist σ o i ++ [o (σ (hist σ o i)).1]

/-- The (box, input) chosen at time step `i`. -/
def step (σ : Strategy c I O) (o : Fin c → O) (i : ℕ) : Fin c × I := σ (hist σ o i)

/-- Along every run the `c` steps use `c` distinct boxes, so every box is measured exactly once. -/
def IsValid (σ : Strategy c I O) : Prop :=
  ∀ o : Fin c → O, Function.Injective fun i : Fin c => (step σ o i).1

/-- The chronological record `(ℓ_i, x_{ℓ_i})_{i}` of boxes and inputs. -/
def record (σ : Strategy c I O) (o : Fin c → O) : Fin c → Fin c × I :=
  fun i => step σ o i

/-- The input given to box `j` along the run in which box `j'` answers `o j'`. -/
def inputOf [Nonempty I] (σ : Strategy c I O) (o : Fin c → O) (j : Fin c) : I :=
  if h : ∃ i : Fin c, (step σ o i).1 = j then (step σ o h.choose).2 else Classical.arbitrary I

end Strategy

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

/-! ## Deterministic adaptive protocols (Eqs. (20), (61)) -/

/-- A deterministic adaptive protocol with database `Fin n → Fin k`, `c` boxes and received
messages `Fin d'`: Alice's strategy for every database value, Bob's strategy for every question
and received message, Bob's guess, and the channel `chan r a m' = p(m' | r, a)` from Alice's
database and outcomes to the received message (Alice's record is a function of `(r, a)`). -/
structure DetProtocol (n k c d' : ℕ) (IA IB OA OB : Type) where
  /-- Alice's strategy for database `r` (`ℓ_i = f_{L_i}`, `x_{ℓ_i} = f_{X_i}`) -/
  alice : (Fin n → Fin k) → Strategy c IA OA
  /-- Bob's strategy for question `s` and received message `m'` (`j_k = f_{J_k}`, `y = f_{Y_k}`) -/
  bob : Fin n → Fin d' → Strategy c IB OB
  /-- Bob's guess `g = f_G(s, m', b)` -/
  guess : Fin n → Fin d' → (Fin c → OB) → Fin k
  /-- the channel `p(m' | r, a)` -/
  chan : (Fin n → Fin k) → (Fin c → OA) → Fin d' → ℝ

/-- Validity: all strategies measure every box once, and `chan` is a stochastic matrix. -/
def DetProtocol.IsValid {n k c d' : ℕ} (π : DetProtocol n k c d' IA IB OA OB) : Prop :=
  (∀ r, Strategy.IsValid (π.alice r)) ∧ (∀ s m', Strategy.IsValid (π.bob s m')) ∧
  (∀ r a m', 0 ≤ π.chan r a m') ∧ (∀ r a, ∑ m', π.chan r a m' = 1)

/-- Sample space `(r, a, b, m')` of a deterministic protocol. -/
abbrev DetΩ (n k c d' : ℕ) (OA OB : Type) : Type :=
  (Fin n → Fin k) × (Fin c → OA) × (Fin c → OB) × Fin d'

/-- Joint law (61) of `(r, a, b, m')` for Bob's question `s`:
`p(r) p(m' | r, a) ∏_j P_j(a_j, b_j | x_j, y_j)` with `x = x(r, a)` and `y = y(s, m', b)` the
inputs the adaptive strategies give to each box. Bob's guess is `G_s = guess s m' b`. -/
def detLaw {n k c d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : DetProtocol n k c d' IA IB OA OB) (s : Fin n) : DetΩ n k c d' OA OB → ℝ :=
  fun ω => pR ω.1 * π.chan ω.1 ω.2.1 ω.2.2.2 *
    ∏ j, boxes j (ω.2.1 j) (ω.2.2.1 j) (Strategy.inputOf (π.alice ω.1) ω.2.1 j)
      (Strategy.inputOf (π.bob s ω.2.2.2) ω.2.2.1 j)

/-- Alice's side of (61): the law of `(r, a, m')`,
`p(r) p(m' | r, a) ∏_j pA_j(a_j | x_j(r, a))` (the marginal of (61) for non-signalling boxes). -/
def detAliceLaw {n k c d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : DetProtocol n k c d' IA IB OA OB) : (Fin n → Fin k) × (Fin c → OA) × Fin d' → ℝ :=
  fun ω => pR ω.1 * π.chan ω.1 ω.2.1 ω.2.2 *
    ∏ j, margA (boxes j) (ω.2.1 j) (Strategy.inputOf (π.alice ω.1) ω.2.1 j)

/-! ## Deterministic single-copy protocols (Eq. (19)) -/

/-- A deterministic single-copy protocol (Eq. (19)): `x = f_X(r)`, `y = f_Y(s, m')`,
`g = f_G(s, m', b)` and a channel `chan r a m' = p(m' | r, a)`. -/
structure SingleProtocol (n k d' : ℕ) (IA IB OA OB : Type) where
  /-- Alice's input `x = f_X(r)` -/
  fX : (Fin n → Fin k) → IA
  /-- Bob's input `y = f_Y(s, m')` -/
  fY : Fin n → Fin d' → IB
  /-- Bob's guess `g = f_G(s, m', b)` -/
  fG : Fin n → Fin d' → OB → Fin k
  /-- the channel `p(m' | r, a)` -/
  chan : (Fin n → Fin k) → OA → Fin d' → ℝ

/-- Validity of a single-copy protocol: `chan` is a stochastic matrix. -/
def SingleProtocol.IsValid {n k d' : ℕ} (π : SingleProtocol n k d' IA IB OA OB) : Prop :=
  (∀ r a m', 0 ≤ π.chan r a m') ∧ ∀ r a, ∑ m', π.chan r a m' = 1

/-- Sample space `(r, a, b, m')` of a single-copy protocol. -/
abbrev SingleΩ (n k d' : ℕ) (OA OB : Type) : Type := (Fin n → Fin k) × OA × OB × Fin d'

/-- Joint law of `(r, a, b, m')` for question `s`: `p(r) p(m' | r, a) p(a, b | f_X(r), f_Y(s, m'))`;
Bob's guess is `G_s = f_G(s, m', b)`. -/
def singleLaw {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : SingleProtocol n k d' IA IB OA OB) (s : Fin n) : SingleΩ n k d' OA OB → ℝ :=
  fun ω => pR ω.1 * π.chan ω.1 ω.2.1 ω.2.2.2 * P ω.2.1 ω.2.2.1 (π.fX ω.1) (π.fY s ω.2.2.2)

/-- Joint law of `(r, a, b_y, m')` when Bob measures the fixed input `y` (the variable `B_y` of
Eq. (52)): `p(r) p(m' | r, a) p(a, b | f_X(r), y)`. -/
def singleLawAt {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : SingleProtocol n k d' IA IB OA OB) (y : IB) : SingleΩ n k d' OA OB → ℝ :=
  fun ω => pR ω.1 * π.chan ω.1 ω.2.1 ω.2.2.2 * P ω.2.1 ω.2.2.1 (π.fX ω.1) y

/-- Alice's side: the law `p(r) pA(a | f_X(r)) p(m' | r, a)` of `(r, a, m')`. -/
def singleAliceLaw {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : SingleProtocol n k d' IA IB OA OB) : (Fin n → Fin k) × OA × Fin d' → ℝ :=
  fun ω => pR ω.1 * margA P ω.2.1 (π.fX ω.1) * π.chan ω.1 ω.2.1 ω.2.2

/-! ## General (randomized) protocols -/

/-- A general protocol: Alice uses deterministic strategy `alice i` with probability `wA i`
(`i : Fin KA`), Bob independently uses strategy `bob j` and guess `guess j` with probability
`wB j`; Alice's message is `m = enc(r, x, a) ∈ Fin d`, with `x` her chronological record of
(box, input), and Bob receives `m' ∈ Fin d'` with probability `chan m m'`. -/
structure Protocol (n k c d d' : ℕ) (IA IB OA OB : Type) where
  /-- number of Alice's deterministic strategies in her mixture -/
  KA : ℕ
  /-- their weights -/
  wA : Fin KA → ℝ
  /-- Alice's deterministic strategies -/
  alice : Fin KA → (Fin n → Fin k) → Strategy c IA OA
  /-- number of Bob's deterministic strategies in his mixture -/
  KB : ℕ
  /-- their weights -/
  wB : Fin KB → ℝ
  /-- Bob's deterministic strategies -/
  bob : Fin KB → Fin n → Fin d' → Strategy c IB OB
  /-- Bob's guesses -/
  guess : Fin KB → Fin n → Fin d' → (Fin c → OB) → Fin k
  /-- Alice's encoder `m = enc(r, x, a)` -/
  enc : (Fin n → Fin k) → (Fin c → Fin c × IA) → (Fin c → OA) → Fin d
  /-- the channel `W(m' | m)` -/
  chan : Fin d → Fin d' → ℝ

/-- Validity of a general protocol: probability weights, valid strategies, stochastic channel. -/
def Protocol.IsValid {n k c d d' : ℕ} (π : Protocol n k c d d' IA IB OA OB) : Prop :=
  IsProbVec π.wA ∧ IsProbVec π.wB ∧
  (∀ i r, Strategy.IsValid (π.alice i r)) ∧ (∀ j s m', Strategy.IsValid (π.bob j s m')) ∧
  (∀ m m', 0 ≤ π.chan m m') ∧ (∀ m, ∑ m', π.chan m m' = 1)

/-- Sample space `(i, j, r, a, b, m')` of a general protocol. -/
abbrev GenΩ {n k c d d' : ℕ} (π : Protocol n k c d d' IA IB OA OB) : Type :=
  Fin π.KA × Fin π.KB × (Fin n → Fin k) × (Fin c → OA) × (Fin c → OB) × Fin d'

/-- Alice's record `x` in the sample point `ω`. -/
def Protocol.recX {n k c d d' : ℕ} (π : Protocol n k c d d' IA IB OA OB) (i : Fin π.KA)
    (r : Fin n → Fin k) (a : Fin c → OA) : Fin c → Fin c × IA :=
  Strategy.record (π.alice i r) a

/-- Joint law for Bob's question `s`:
`wA(i) wB(j) p(r) W(m' | enc(r, x, a)) ∏_l P_l(a_l, b_l | x_l, y_l)` with the inputs `x_l, y_l`
given by the strategies `alice i r` and `bob j s m'`. Bob's guess is `guess j s m' b`. -/
def genLaw {n k c d d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) (s : Fin n) : GenΩ π → ℝ :=
  fun ω => π.wA ω.1 * π.wB ω.2.1 * pR ω.2.2.1 *
    π.chan (π.enc ω.2.2.1 (π.recX ω.1 ω.2.2.1 ω.2.2.2.1) ω.2.2.2.1) ω.2.2.2.2.2 *
    ∏ l, boxes l (ω.2.2.2.1 l) (ω.2.2.2.2.1 l)
      (Strategy.inputOf (π.alice ω.1 ω.2.2.1) ω.2.2.2.1 l)
      (Strategy.inputOf (π.bob ω.2.1 s ω.2.2.2.2.2) ω.2.2.2.2.1 l)

/-- Alice's side of a general protocol: the law of `(i, r, a, m')`,
`wA(i) p(r) W(m' | enc(r, x, a)) ∏_l pA_l(a_l | x_l)`. -/
def genAliceLaw {n k c d d' : ℕ} (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) :
    Fin π.KA × (Fin n → Fin k) × (Fin c → OA) × Fin d' → ℝ :=
  fun ω => π.wA ω.1 * pR ω.2.1 * π.chan (π.enc ω.2.1 (π.recX ω.1 ω.2.1 ω.2.2.1) ω.2.2.1) ω.2.2.2 *
    ∏ l, margA (boxes l) (ω.2.2.1 l) (Strategy.inputOf (π.alice ω.1 ω.2.1) ω.2.2.1 l)

end

end InfoCausalityGW


