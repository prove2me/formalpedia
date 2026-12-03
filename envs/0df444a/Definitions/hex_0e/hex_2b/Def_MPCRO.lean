-- Prove2me | Definitions.hex_0e.hex_2b.Def_MPCRO
-- name    : MPCRO
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-01T00:54:03.438752+00:00
-- url     : https://prove2.me/theorems/0e2b1960-0fc6-5948-82ca-f238afcd28d3
-- title:
--   Secure computation with preprocessing relative to a random oracle
-- statement:
--   Model for $n$-party computation with preprocessing relative to a random oracle. The **oracle** is a uniformly random function $O : X \to \{0,1\}^\ell$ on a finite set $X$ (`KAQROM.Oracle`), and oracle algorithms are adaptive query trees (`PIRLB.OComp`).
--
--   A **protocol** has a dealer that, from uniform coins and with oracle access, outputs correlated randomness $r_a$ for each party $a$ before the inputs are chosen. It then runs a fixed number of synchronous rounds. In each round, party $a$ computes a bit-string message to every party from its input $x_a$, $r_a$, its uniform random tape, the messages it has sent and received, and its own earlier oracle queries and answers. Finally each party computes its output. The oracle, dealer coins and tapes are uniform and independent.
--
--   - `QueryBound Q`: the dealer and all parties make at most $Q$ queries in total, for every input, oracle and coins.
--   - `Correct f ε`: on every input every party outputs $f(x)_a$ with probability at least $1-\varepsilon$.
--   - `CutPrivateFor f S δ q`: for inputs $x, x'$ on which the parties in $S$ have equal inputs and equal outputs, every adversary making at most $q$ queries that sees $(r_a)_{a\in S}$ and all messages between $S$ and its complement has distinguishing advantage at most $2\delta$. `CutPrivate f t δ q` asks this for every $|S|\le t$. This is implied by standard simulation-based semi-honest privacy.
--   - `SelfDelimiting`: given the earlier messages between $a$ and $b$, no possible next message from $a$ to $b$ is a proper prefix of another one.
--   - `cost`, `cut`, `expCost`: total message length between distinct parties, the transcript restricted to messages crossing a cut, and the expected cost on an input.
--
--   It also defines single-server PIR (`PIR.In`, `PIR.Out`, `PIR.f`), the paper's selection functions `select` ($b_a\cdot D[z_1\oplus\cdots\oplus z_n]$ with $D = d_1\|\cdots\|d_n\|0\cdots$) and `hmSelect` (the last party learns entry $z$ of $d_1\|\cdots\|d_t$), and fan-in-2 arithmetic circuits with size = number of gates.
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Sections 4.1–4.2, Definitions 4.1, 4.3, 4.6; Theorem 5.7 (function f_ℓ); Theorem 5.8.

import Mathlib
import Definitions.hex_f3.hex_64.Def_PIRLB
import Definitions.hex_5f.hex_39.Def_KAQROM_Oracle

/-!
# Secure computation with preprocessing relative to a random oracle

Model for the classical lower bounds of "Secure MPC from a random oracle" (Hoover, Persiano,
Yeo). The oracle is a uniformly random function `X → {0,1}^ℓ` (`KAQROM.Oracle X ℓ`), oracle
algorithms are adaptive query trees (`PIRLB.OComp`), and all other randomness is uniform over
finite types. Parties, the dealer and adversaries are computationally unbounded; only their
oracle queries are counted.
-/

namespace MPCRO

open PIRLB (OComp prob Bits)

/-- The average of `g` under the uniform distribution on a finite type. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) : ℝ :=
  (∑ ω, g ω) / (Fintype.card Ω : ℝ)

/-- The messages of one round: `m a b` is the message party `a` sends to party `b`. -/
abbrev RoundMsgs (n : ℕ) := Fin n → Fin n → Bits

/-- A transcript: the messages of each round, in order. -/
abbrev Transcript (n : ℕ) := List (RoundMsgs n)

/-- What party `a` has seen of a transcript: for every round and every party `b`, the message
`a` sent to `b` and the message `a` received from `b`. -/
def history {n : ℕ} (τ : Transcript n) (a : Fin n) : List (Fin n → Bits × Bits) :=
  τ.map fun m b => (m a b, m b a)

/-- The communication of a transcript in bits: the total length of all messages between
distinct parties. -/
def cost {n : ℕ} (τ : Transcript n) : ℕ :=
  (τ.map fun m => ∑ a : Fin n, ∑ b : Fin n, if a = b then 0 else (m a b).length).sum

/-- The part of a transcript that crosses between `S` and its complement: every other message
is replaced by the empty message. -/
def cut {n : ℕ} (S : Finset (Fin n)) (τ : Transcript n) : Transcript n :=
  τ.map fun m a b => if (a ∈ S ↔ b ∈ S) then [] else m a b

/-- The message from `a` to `b` in round `j` (empty if there is no round `j`). -/
def msgAt {n : ℕ} (τ : Transcript n) (j : ℕ) (a b : Fin n) : Bits :=
  (τ.getD j fun _ _ => []) a b

/-- An `n`-party protocol with preprocessing relative to an oracle `X → {0,1}^ℓ`; party `a`
has input type `In a` and output type `Out a`.

* Preprocessing: a trusted dealer with coins `ΩD` and oracle access samples correlated
  randomness `r a : Corr` for every party, before the inputs are chosen.
* Online phase: every party has a private random tape in `Tape` and the protocol runs for
  `rounds` synchronous rounds over private point-to-point channels. In each round party `a`
  computes its messages to all parties from its input, its correlated randomness, its tape,
  what it has sent and received so far and its own earlier oracle queries with their answers.
* After the last round party `a` computes its output from the same data. -/
structure Protocol (n : ℕ) (X : Type) (ℓ : ℕ) (In Out : Fin n → Type) where
  /-- Correlated randomness of one party. -/
  Corr : Type
  /-- Coins of the dealer. -/
  ΩD : Type
  [fintypeΩD : Fintype ΩD]
  [nonemptyΩD : Nonempty ΩD]
  /-- The dealer. -/
  deal : ΩD → OComp X (KAQROM.Bits ℓ) (Fin n → Corr)
  /-- Random tape of one party. -/
  Tape : Type
  [fintypeTape : Fintype Tape]
  [nonemptyTape : Nonempty Tape]
  /-- Number of online rounds. -/
  rounds : ℕ
  /-- Party `a`'s messages of the next round, indexed by recipient. -/
  send : (a : Fin n) → In a → Corr → Tape → List (Fin n → Bits × Bits) →
    List (X × KAQROM.Bits ℓ) → OComp X (KAQROM.Bits ℓ) (Fin n → Bits)
  /-- Party `a`'s output. -/
  output : (a : Fin n) → In a → Corr → Tape → List (Fin n → Bits × Bits) →
    List (X × KAQROM.Bits ℓ) → OComp X (KAQROM.Bits ℓ) (Out a)

attribute [instance] Protocol.fintypeΩD Protocol.nonemptyΩD Protocol.fintypeTape
  Protocol.nonemptyTape

/-- The state of an online execution: the transcript so far and every party's oracle queries
with their answers. -/
structure ExecState (n : ℕ) (X : Type) (ℓ : ℕ) where
  msgs : Transcript n
  qa : Fin n → List (X × KAQROM.Bits ℓ)

namespace Protocol

variable {n : ℕ} {X : Type} {ℓ : ℕ} {In Out : Fin n → Type} (P : Protocol n X ℓ In Out)

/-- One online round with oracle `O`, inputs `x`, correlated randomness `r` and tapes `τ`. -/
def step (O : KAQROM.Oracle X ℓ) (x : ∀ a, In a) (r : Fin n → P.Corr) (τ : Fin n → P.Tape)
    (s : ExecState n X ℓ) : ExecState n X ℓ :=
  let c := fun a => P.send a (x a) (r a) (τ a) (history s.msgs a) (s.qa a)
  { msgs := s.msgs ++ [fun a b => (c a).eval O b]
    qa := fun a => s.qa a ++ ((c a).queries O).map fun y => (y, O y) }

/-- The randomness of an execution: the oracle, the dealer's coins and the parties' tapes,
all uniform and independent. -/
abbrev Coins := KAQROM.Oracle X ℓ × P.ΩD × (Fin n → P.Tape)

/-- The correlated randomness. -/
def corr (ω : P.Coins) : Fin n → P.Corr := (P.deal ω.2.1).eval ω.1

/-- The online execution on inputs `x`. -/
def exec (x : ∀ a, In a) (ω : P.Coins) : ExecState n X ℓ :=
  (P.step ω.1 x (P.corr ω) ω.2.2)^[P.rounds] ⟨[], fun _ => []⟩

/-- The transcript of the online phase on inputs `x`. -/
def trans (x : ∀ a, In a) (ω : P.Coins) : Transcript n := (P.exec x ω).msgs

/-- The output computation of party `a`. -/
def outComp (x : ∀ a, In a) (ω : P.Coins) (a : Fin n) : OComp X (KAQROM.Bits ℓ) (Out a) :=
  P.output a (x a) (P.corr ω a) (ω.2.2 a) (history (P.trans x ω) a) ((P.exec x ω).qa a)

/-- The output of party `a` on inputs `x`. -/
def out (x : ∀ a, In a) (ω : P.Coins) (a : Fin n) : Out a := (P.outComp x ω a).eval ω.1

/-- The total number of oracle queries of the dealer and of all parties. -/
def queryCount (x : ∀ a, In a) (ω : P.Coins) : ℕ :=
  ((P.deal ω.2.1).queries ω.1).length + ∑ a, ((P.exec x ω).qa a).length
    + ∑ a, ((P.outComp x ω a).queries ω.1).length

/-- The dealer and the parties make at most `Q` oracle queries in total, on every input, for
every oracle and all coins. -/
def QueryBound (Q : ℕ) : Prop := ∀ x ω, P.queryCount x ω ≤ Q

/-- Messages are self-delimiting: once the messages exchanged between `a` and `b` in earlier
rounds are fixed, no possible message from `a` to `b` in the next round is a proper prefix of
another (across all inputs, oracles and coins). -/
def SelfDelimiting : Prop :=
  ∀ (x x' : ∀ a, In a) (ω ω' : P.Coins) (j : ℕ) (a b : Fin n), a ≠ b →
    (∀ j' < j, msgAt (P.trans x ω) j' a b = msgAt (P.trans x' ω') j' a b ∧
      msgAt (P.trans x ω) j' b a = msgAt (P.trans x' ω') j' b a) →
    msgAt (P.trans x ω) j a b <+: msgAt (P.trans x' ω') j a b →
    msgAt (P.trans x ω) j a b = msgAt (P.trans x' ω') j a b

/-- The expected communication of the online phase on inputs `x`. -/
noncomputable def expCost [Fintype X] [DecidableEq X] (x : ∀ a, In a) : ℝ :=
  avg fun ω : P.Coins => (cost (P.trans x ω) : ℝ)

/-- `ε`-correctness for `f`: on every input every party outputs its value of `f` with
probability at least `1 - ε`. -/
def Correct [Fintype X] [DecidableEq X] (f : (∀ a, In a) → ∀ a, Out a) (ε : ℝ) : Prop :=
  ∀ (x : ∀ a, In a) (a : Fin n), 1 - ε ≤ prob fun ω : P.Coins => P.out x ω a = f x a

/-- The correlated randomness of the parties in `S`. -/
def corrOn (S : Finset (Fin n)) (r : Fin n → P.Corr) : Fin n → Option P.Corr :=
  fun a => if a ∈ S then some (r a) else none

/-- Privacy for the set `S` against adversaries making at most `q` oracle queries: for two
inputs on which the parties in `S` have the same inputs and the same outputs, an adversary that
sees the correlated randomness of `S` and all messages between `S` and the other parties
distinguishes the two executions with advantage at most `2δ`. -/
def CutPrivateFor [Fintype X] [DecidableEq X] (f : (∀ a, In a) → ∀ a, Out a)
    (S : Finset (Fin n)) (δ : ℝ) (q : ℕ) : Prop :=
  ∀ x x' : ∀ a, In a, (∀ a ∈ S, x a = x' a) → (∀ a ∈ S, f x a = f x' a) →
    ∀ A : (Fin n → Option P.Corr) → Transcript n → OComp X (KAQROM.Bits ℓ) Bool,
      (∀ r τ, (A r τ).QueryBounded q) →
      |prob (fun ω : P.Coins =>
          (A (P.corrOn S (P.corr ω)) (cut S (P.trans x ω))).eval ω.1 = true) -
        prob (fun ω : P.Coins =>
          (A (P.corrOn S (P.corr ω)) (cut S (P.trans x' ω))).eval ω.1 = true)| ≤ 2 * δ

/-- Privacy against `t` non-adaptive corruptions: `CutPrivateFor` every set of at most `t`
parties. -/
def CutPrivate [Fintype X] [DecidableEq X] (f : (∀ a, In a) → ∀ a, Out a) (t : ℕ) (δ : ℝ)
    (q : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ t → P.CutPrivateFor f S δ q

end Protocol

/-! ## Single-server PIR with correlated randomness

Party `0` is the server with a database of `N` entries in `V`, party `1` is the client with an
index; the client outputs the indexed entry and the server outputs nothing. -/

namespace PIR

/-- Inputs: the server holds a database, the client an index. -/
def In (N : ℕ) (V : Type) : Fin 2 → Type
  | 0 => Fin N → V
  | 1 => Fin N

/-- Outputs: nothing for the server, an entry for the client. -/
def Out (V : Type) : Fin 2 → Type
  | 0 => Unit
  | 1 => V

/-- The inputs with database `D` and index `i`. -/
def input {N : ℕ} {V : Type} (D : Fin N → V) (i : Fin N) : ∀ a, In N V a
  | 0 => D
  | 1 => i

/-- The PIR functionality: the client learns `D[i]`. -/
def f (N : ℕ) (V : Type) (x : ∀ a, In N V a) : ∀ a, Out V a
  | 0 => ()
  | 1 => (x 0 : Fin N → V) (x 1)

end PIR

/-! ## The functions of the MPC lower bounds -/

/-- The natural number with binary digits `z` (least significant first). -/
def ofBits {m : ℕ} (z : Fin m → Bool) : ℕ := ∑ k : Fin m, if z k then 2 ^ (k : ℕ) else 0

/-- `0`/`1` as a field element. -/
def boolK (K : Type) [Zero K] [One K] (b : Bool) : K := if b then 1 else 0

/-- Entry `j` of the concatenation `d₀ ‖ d₁ ‖ ⋯ ‖ d_{p-1} ‖ 0 ‖ 0 ‖ ⋯` of `p` blocks of `ℓ`
field elements. -/
def concatEntry {K : Type} [Zero K] {p ℓ : ℕ} (d : Fin p → Fin ℓ → K) (j : ℕ) : K :=
  if h : j < p * ℓ then
    (d (finProdFinEquiv.symm ⟨j, h⟩).1 (finProdFinEquiv.symm ⟨j, h⟩).2) else 0

/-- Input of a party for `select`: `ℓ` field elements `d`, an index share `z` of
`⌈log₂(nℓ)⌉` bits and a bit `b`. -/
abbrev SelIn (n ℓ : ℕ) (K : Type) := (Fin ℓ → K) × (Fin (Nat.clog 2 (n * ℓ)) → Bool) × Bool

/-- The function `f_ℓ` of the preprocessing lower bound: with `D = d₁ ‖ ⋯ ‖ d_n ‖ 0 ⋯ 0` and
`Z = z₁ ⊕ ⋯ ⊕ z_n`, party `a` outputs `b_a · D[Z]`. -/
def select (n ℓ : ℕ) (K : Type) [Zero K] (x : Fin n → SelIn n ℓ K) : Fin n → K := fun a =>
  let Z : Fin (Nat.clog 2 (n * ℓ)) → Bool :=
    fun k => decide ((Finset.univ.filter fun c => (x c).2.1 k = true).card % 2 = 1)
  if (x a).2.2 then concatEntry (fun c => (x c).1) (ofBits Z) else 0

/-- Input of a party for `hmSelect`: `ℓ` field elements and an index of `⌈log₂(tℓ)⌉` bits. -/
abbrev HMIn (t ℓ : ℕ) (K : Type) := (Fin ℓ → K) × (Fin (Nat.clog 2 (t * ℓ)) → Bool)

/-- The function of the honest-majority lower bound: the last party `P_n` outputs entry `z` of
`d₁ ‖ ⋯ ‖ d_t ‖ 0 ⋯ 0`, where `d_a` are the field elements of the first `t` parties and `z` is
the index of `P_n`; all other parties output `0` and the remaining inputs are ignored. -/
def hmSelect (n t ℓ : ℕ) (K : Type) [Zero K] (x : Fin n → HMIn t ℓ K) : Fin n → K := fun a =>
  if (a : ℕ) + 1 = n then
    concatEntry (fun c : Fin t => if h : (c : ℕ) < n then (x ⟨c, h⟩).1 else 0)
      (ofBits (x a).2)
  else 0

/-! ## Arithmetic circuits -/

/-- A gate of an arithmetic circuit over `K`: a constant, or the sum or product of two earlier
wires. -/
inductive Gate (K : Type) where
  | const (c : K)
  | add (i j : ℕ)
  | mul (i j : ℕ)

/-- The value of a gate given the values `w` of the earlier wires. -/
def Gate.eval {K : Type} [Zero K] [Add K] [Mul K] (w : List K) : Gate K → K
  | const c => c
  | add i j => w.getD i 0 + w.getD j 0
  | mul i j => w.getD i 0 * w.getD j 0

/-- An arithmetic circuit of fan-in 2: its wires are the inputs followed by its gates. -/
structure Circuit (K : Type) where
  gates : List (Gate K)

namespace Circuit

variable {K : Type}

/-- The size `|C|` of a circuit: its number of gates. -/
def size (C : Circuit K) : ℕ := C.gates.length

/-- The values of all wires on input `inp`. -/
def wires [Zero K] [Add K] [Mul K] (C : Circuit K) (inp : List K) : List K :=
  C.gates.foldl (fun w g => w ++ [g.eval w]) inp

/-- `C` computes the `n`-party function `f` when every party's input is encoded by `enc`
and the encodings of parties `0, …, n-1` are concatenated: some wire carries each party's
output. -/
def Computes [Zero K] [Add K] [Mul K] {n : ℕ} {I : Type} (C : Circuit K) (enc : I → List K)
    (f : (Fin n → I) → Fin n → K) : Prop :=
  ∃ out : Fin n → ℕ, ∀ (x : Fin n → I) (a : Fin n),
    (C.wires ((List.finRange n).flatMap fun c => enc (x c))).getD (out a) 0 = f x a

end Circuit

/-- The encoding of a `select` input: the `ℓ` field elements, then the bits of `z`, then `b`. -/
def selEnc (n ℓ : ℕ) (K : Type) [Zero K] [One K] (x : SelIn n ℓ K) : List K :=
  List.ofFn x.1 ++ List.ofFn (fun k => boolK K (x.2.1 k)) ++ [boolK K x.2.2]

/-- The encoding of an `hmSelect` input: the `ℓ` field elements, then the bits of `z`. -/
def hmEnc (t ℓ : ℕ) (K : Type) [Zero K] [One K] (x : HMIn t ℓ K) : List K :=
  List.ofFn x.1 ++ List.ofFn (fun k => boolK K (x.2 k))

end MPCRO


