-- Prove2me | Definitions.hex_43.hex_b7.Def_ExactDerandomization
-- name    : ExactDerandomization
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T16:09:02.230177+00:00
-- url     : https://prove2.me/theorems/43b767ef-36f8-5fd9-9e90-5c3ebe29b737
-- title:
--   Logarithmic-space machines with fair coins, and the classes L, RL and BPL (OpenAI's L = RL = BPL challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/LogspaceEquality.lean` (openai/math, result family 103), copied unchanged except that `import Mathlib` is narrowed to the four Mathlib modules they use (each definition elaborates to the same term). The paper sets out its model on p. 2: “We use machines with finite control, an endmarked read-only input, finitely many work tapes, and fresh independent fair bits. Input heads are confined between the endmarkers. All randomized running-time bounds hold on every random tape. Space counts traversed writable cells in bits, including every simultaneously live counter, numerical register and suspended call; visiting a blank work cell counts toward space.” And: “The class $\mathsf{L}$ consists of languages decidable by deterministic machines in $O(\log(n+2))$ work space. … The class $\mathsf{RL}$ permits polynomial-time randomized machines in this space, with acceptance probability zero on no inputs and at least $1/2$ on yes inputs. For $\mathsf{BPL}$, the corresponding probabilities are at most $1/3$ and at least $2/3$.”
--
--   **Words and languages.** A word is a finite list of bits (`Word`), a language a set of words (`Language`), and a coin tape an infinite sequence of bits (`CoinTape`).
--
--   **Machines.** A `Machine q w h` has states $\{0, \dots, q\}$, $w$ work tapes and $h$ heads on the input. Each state either outputs a Boolean answer (`output`), which makes it halting, or not. The `transition` function maps the current state, the $h$ input symbols under the input heads, the $w$ bits under the work heads, and one coin bit to an action: a next state, one bit written on each work tape, and a move (left, stay or right) for each work head and each input head.
--
--   **Input.** On an input $x$ of length $n$ the input positions are $0, \dots, n+1$: position $0$ holds a left endmarker, positions $1, \dots, n$ the bits of $x$, and position $n+1$ a right endmarker (`readInput`). An input head never leaves this range: a left move at $0$ and a right move at $n+1$ leave it in place (`Direction.moveInput`).
--
--   **Runs.** Work tapes are indexed by the integers and hold bits, all `false` at the start; every head starts at position $0$ in the initial state (`Machine.initial`). One step (`Machine.step`) leaves a configuration in a halting state unchanged; otherwise it applies the transition to what the heads read and the coin bit, writes each work bit at the work head's current position, and then moves the heads. `Machine.run x coins t` is the configuration after $t$ steps, step $s$ using coin `coins s`.
--
--   **Resources.** `spaceThrough x coins t` is the sum over the work tapes of the number of distinct positions the tape's head occupies at times $0, \dots, t$. A machine is `LogSpace` if there is $c > 0$ with $\text{spaceThrough}(x, \text{coins}, t) \le c \lceil \log_2(|x|+2) \rceil$ for every input, coin tape and time. It is `Deterministic` if its transition ignores the coin bit. `HaltsBy x t` says that on every coin tape the state at time $t$ is halting. `Decides A` says that every input $x$ has a time $t$ and an answer $b$, with $b$ true exactly when $x \in A$, such that on every coin tape the machine outputs $b$ at time $t$.
--
--   **Acceptance probability.** `acceptanceProbability x t` is the fraction, among the $2^t$ bit strings of length $t$, of those which, used as the first $t$ coins (the rest `false`, `extendCoins`), make the machine output `true` at time $t$; it is a rational number.
--
--   **Classes.** With the clock $T_{c,k}(n) = c\,(n+2)^k$ (`polynomialClock`):
--   - `L` is the set of languages decided by some deterministic `LogSpace` machine (no time bound is imposed);
--   - `RL` is the set of languages $A$ for which some `LogSpace` machine and some $c > 0$, $k$ satisfy, for every input $x$: the machine halts by time $T_{c,k}(|x|)$ on every coin tape, its acceptance probability at that time is at least $1/2$ if $x \in A$, and it is $0$ if $x \notin A$;
--   - `BPL` is the same with at least $2/3$ for $x \in A$ and at most $1/3$ for $x \notin A$.
--
--   The model's work tapes hold bits with no separate blank symbol, and a machine may have several input heads; the paper's model on p. 2 does not fix these details.
-- source:
--   OpenAI, Exact Derandomization of Logarithmic Space: L = RL = BPL, OpenAI Math Release preprint, September 23, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exact-Derandomization-of-Logarithmic-Space-L-equals-RL-equals-BPL-September-23-2026/paper.pdf, p. 2, §1 (the machine model and the classes L, RL and BPL); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogspaceEquality.lean (result family 103), Apache License 2.0

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

namespace OAI

/-! Exact logarithmic-space derandomization for finite transition-table machines. -/

namespace ExactDerandomization

abbrev Word := List Bool
abbrev Language := Set Word
abbrev CoinTape := ℕ → Bool

inductive Direction where
  | left | stay | right
  deriving DecidableEq

inductive InputSymbol where
  | leftMarker | bit (b : Bool) | rightMarker
  deriving DecidableEq

def Direction.move (d : Direction) (z : ℤ) : ℤ :=
  match d with
  | .left => z - 1
  | .stay => z
  | .right => z + 1

def Direction.moveInput (d : Direction) {n : ℕ} (i : Fin (n + 2)) : Fin (n + 2) :=
  match d with
  | .left => ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  | .stay => i
  | .right => ⟨min (i.val + 1) (n + 1), by omega⟩

def readInput (x : Word) (i : Fin (x.length + 2)) : InputSymbol :=
  if i.val = 0 then .leftMarker else
    match x[i.val - 1]? with
    | some b => .bit b
    | none => .rightMarker

structure Action (q w h : ℕ) where
  nextState : Fin (q + 1)
  write : Fin w → Bool
  workMove : Fin w → Direction
  inputMove : Fin h → Direction

structure Machine (q w h : ℕ) where
  initialState : Fin (q + 1)
  output : Fin (q + 1) → Option Bool
  transition : Fin (q + 1) → (Fin h → InputSymbol) → (Fin w → Bool) → Bool →
    Action q w h

structure Configuration (q w h n : ℕ) where
  state : Fin (q + 1)
  inputPos : Fin h → Fin (n + 2)
  workPos : Fin w → ℤ
  work : Fin w → ℤ → Bool

namespace Machine

variable {q w h : ℕ}

def initial (M : Machine q w h) (n : ℕ) : Configuration q w h n where
  state := M.initialState
  inputPos := fun _ => ⟨0, by omega⟩
  workPos := fun _ => 0
  work := fun _ _ => false

def step (M : Machine q w h) (x : Word) (b : Bool)
    (c : Configuration q w h x.length) : Configuration q w h x.length :=
  match M.output c.state with
  | some _ => c
  | none =>
    let a := M.transition c.state (fun j => readInput x (c.inputPos j))
      (fun k => c.work k (c.workPos k)) b
    { state := a.nextState
      inputPos := fun j => (a.inputMove j).moveInput (c.inputPos j)
      workPos := fun k => (a.workMove k).move (c.workPos k)
      work := fun k => Function.update (c.work k) (c.workPos k) (a.write k) }

def run (M : Machine q w h) (x : Word) (coins : CoinTape) :
    ℕ → Configuration q w h x.length
  | 0 => M.initial x.length
  | t + 1 => M.step x (coins t) (M.run x coins t)

def spaceThrough (M : Machine q w h) (x : Word) (coins : CoinTape) (t : ℕ) : ℕ :=
  ∑ k : Fin w, ((Finset.range (t + 1)).image
    (fun s => (M.run x coins s).workPos k)).card

def LogSpace (M : Machine q w h) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (x : Word) (coins : CoinTape) (t : ℕ),
    M.spaceThrough x coins t ≤ c * Nat.clog 2 (x.length + 2)

def Deterministic (M : Machine q w h) : Prop :=
  ∀ s i v, M.transition s i v false = M.transition s i v true

def HaltsBy (M : Machine q w h) (x : Word) (t : ℕ) : Prop :=
  ∀ coins : CoinTape, ∃ b : Bool, M.output (M.run x coins t).state = some b

def Decides (M : Machine q w h) (A : Language) : Prop :=
  ∀ x : Word, ∃ (t : ℕ) (b : Bool),
    (b = true ↔ x ∈ A) ∧ ∀ coins : CoinTape,
      M.output (M.run x coins t).state = some b

def extendCoins {t : ℕ} (bits : Fin t → Bool) : CoinTape :=
  fun s => if hs : s < t then bits ⟨s, hs⟩ else false

def acceptanceProbability (M : Machine q w h) (x : Word) (t : ℕ) : ℚ :=
  ((Finset.univ.filter (fun bits : Fin t → Bool =>
    M.output (M.run x (extendCoins bits) t).state = some true)).card : ℚ) /
    (2 : ℚ) ^ t

end Machine

def polynomialClock (c k n : ℕ) : ℕ := c * (n + 2) ^ k

def L : Set Language :=
  {A | ∃ (q w h : ℕ) (M : Machine q w h),
    M.Deterministic ∧ M.LogSpace ∧ M.Decides A}

def RL : Set Language :=
  {A | ∃ (q w h : ℕ) (M : Machine q w h),
    M.LogSpace ∧ ∃ (c k : ℕ), 0 < c ∧ ∀ x : Word,
      M.HaltsBy x (polynomialClock c k x.length) ∧
      (x ∈ A → (1 / 2 : ℚ) ≤ M.acceptanceProbability x
        (polynomialClock c k x.length)) ∧
      (x ∉ A → M.acceptanceProbability x (polynomialClock c k x.length) = 0)}

def BPL : Set Language :=
  {A | ∃ (q w h : ℕ) (M : Machine q w h),
    M.LogSpace ∧ ∃ (c k : ℕ), 0 < c ∧ ∀ x : Word,
      M.HaltsBy x (polynomialClock c k x.length) ∧
      (x ∈ A → (2 / 3 : ℚ) ≤ M.acceptanceProbability x
        (polynomialClock c k x.length)) ∧
      (x ∉ A → M.acceptanceProbability x (polynomialClock c k x.length) ≤ (1 / 3 : ℚ))}

end ExactDerandomization

end OAI


