-- Prove2me | Definitions.hex_88.hex_09.Def_AHU_Models_TuringMachine
-- name    : AHU_Models_TuringMachine
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:25.575309+00:00
-- url     : https://prove2.me/theorems/88096b94-8fd2-5792-918f-c6ce5b56e0fd
-- title:
--   Multitape Turing machines (Q, T, I, δ, b, q₀, q_f): moves, acceptance and halting time
-- statement:
--   A **$k$-tape Turing machine** $M=(Q,T,I,\delta,b,q_0,q_f)$ has $k$ tapes infinite to the right, each with a read–write head, a finite set $Q$ of states, a finite set $T$ of tape symbols, input symbols $I\subseteq T$, a blank $b\in T-I$, an initial state $q_0$, a final (accepting) state $q_f$, and a next-move function $\delta$ mapping a subset of $Q\times T^k$ to $Q\times(T\times\{L,R,S\})^k$. If $\delta(q,a_1,\dots,a_k)=(q',(a_1',d_1),\dots,(a_k',d_k))$ and $M$ is in state $q$ with the $i$-th head scanning $a_i$, then in one move $M$ enters $q'$, changes $a_i$ to $a_i'$ and moves the $i$-th head in direction $d_i$. Initially the first tape holds the input string from its leftmost cell, all other cells are blank, every head is at the left end and the state is $q_0$. The string is **accepted** if $M$ makes a sequence of moves in which it eventually enters $q_f$. The **time complexity** $T(n)$ is the maximum number of moves made on any input of length $n$; it is undefined if $M$ does not halt on some input of length $n$.
--
--   **Formalization Note** The tape symbols are a type $\Gamma$ with the input symbols embedded injectively, and the blank is not an input symbol. An instantaneous description records the state, the contents of every cell (numbered from $0$) and every head position. The machine halts when $\delta$ is undefined, and also when some head would move left from the leftmost cell (the book does not cover this case). `HaltsIn M w t` says that $M$ makes exactly $t$ moves on $w$ and then has no next move.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §1.6, pp. 26–30 (Fig. 1.19)

import Mathlib

/-!
Multitape Turing machines of Aho, Hopcroft & Ullman, *The Design and Analysis of Computer
Algorithms* (1974), §1.6, pp. 26–31.

A `k`-tape Turing machine `M = (Q, T, I, δ, b, q₀, q_f)` has `k` tapes infinite to the right,
a finite set `Q` of states, a finite set `T` of tape symbols, input symbols `I ⊆ T`, a blank
`b ∈ T − I`, an initial state `q₀`, a final (accepting) state `q_f`, and a next-move function `δ`
mapping a subset of `Q × Tᵏ` to `Q × (T × {L, R, S})ᵏ` (p. 27). In one move, in state `q` with
the `i`-th head scanning `aᵢ`, if `δ(q, a₁, …, a_k) = (q', (a'₁, d₁), …, (a'_k, d_k))` the machine
enters `q'`, prints `a'ᵢ` over `aᵢ` and moves the `i`-th head in direction `dᵢ`. The input string
is on the first tape from the leftmost cell, all other cells blank, every head on the leftmost
cell, the state `q₀`; the string is accepted if the machine eventually enters `q_f` (pp. 27, 30).
The time complexity is the maximum number of moves on any input of length `n` (p. 30).

Conventions: the tape symbols are a type `Γ` with the input symbols embedded by the injective
map `inp` (`I ⊆ T`); a configuration (the book's instantaneous description) records the state,
the contents of every tape cell (cells numbered from `0` at the left end) and every head position.
The book leaves open what happens when a head is to move left from the leftmost cell (Example
1.8 is designed so that this does not happen, p. 29); here such a move is not possible, so the
machine has no next move and halts.
-/

namespace AHU.Models

/-- Head directions: left, right, stationary (p. 26). -/
inductive Dir
  | L
  | R
  | S
  deriving DecidableEq

/-- A `k`-tape Turing machine with input symbols `I`, states `Q` and tape symbols `Γ` (p. 27).
`δ q a = none` means that `δ` is undefined at `(q, a₁, …, a_k)`. -/
structure TM (k : ℕ) (I Q Γ : Type) where
  /-- the input symbols as tape symbols (`I ⊆ T`) -/
  inp : I → Γ
  inp_injective : Function.Injective inp
  /-- the blank `b ∈ T − I` -/
  blank : Γ
  blank_not_input : ∀ a, inp a ≠ blank
  /-- the initial state -/
  q₀ : Q
  /-- the final (accepting) state -/
  q_f : Q
  /-- the next-move function, defined on a subset of `Q × Tᵏ` -/
  δ : Q → (Fin k → Γ) → Option (Q × (Fin k → Γ × Dir))
  /-- there is at least one tape (the first tape holds the input) -/
  tapes_pos : 0 < k

namespace TM

variable {k : ℕ} {I Q Γ : Type}

/-- An instantaneous description (p. 29): the current state, the contents of each tape (cell `n`
of tape `i` is `tape i n`, cells numbered from `0` at the left end) and the head positions. -/
structure ID (k : ℕ) (Q Γ : Type) where
  state : Q
  tape : Fin k → ℕ → Γ
  head : Fin k → ℕ

/-- The new position of a head at cell `h` moved in direction `d`. -/
def moveHead (h : ℕ) : Dir → ℕ
  | .L => h - 1
  | .R => h + 1
  | .S => h

/-- One move `D ⊢ D'` of `M` (p. 27), as a partial function: `none` if `δ` is undefined at the
current state and scanned symbols, or if some head would move left from the leftmost cell. -/
def step (M : TM k I Q Γ) (D : ID k Q Γ) : Option (ID k Q Γ) :=
  match M.δ D.state (fun i => D.tape i (D.head i)) with
  | none => none
  | some (q', act) =>
    if ∃ i, (act i).2 = .L ∧ D.head i = 0 then none
    else some ⟨q', fun i => Function.update (D.tape i) (D.head i) (act i).1,
      fun i => moveHead (D.head i) (act i).2⟩

/-- The initial instantaneous description on input `w = a₁ ⋯ aₙ` (p. 27): state `q₀`, the first
tape holding `a₁ ⋯ aₙ` from its leftmost cell followed by blanks, the other tapes blank, all heads
on the leftmost cells. -/
def initID (M : TM k I Q Γ) (w : List I) : ID k Q Γ :=
  ⟨M.q₀, fun i n => if (i : ℕ) = 0 then (w.map M.inp).getD n M.blank else M.blank, fun _ => 0⟩

/-- The instantaneous description after `t` moves on input `w` (`none` if the machine has halted
before). -/
def trace (M : TM k I Q Γ) (w : List I) : ℕ → Option (ID k Q Γ)
  | 0 => some (M.initID w)
  | t + 1 => (M.trace w t).bind M.step

/-- `M` accepts `w` (p. 30): from the initial instantaneous description, `M` makes a sequence of
moves in which it enters the accepting state `q_f`. -/
def Accepts (M : TM k I Q Γ) (w : List I) : Prop :=
  ∃ t D, M.trace w t = some D ∧ D.state = M.q_f

/-- The language accepted by `M` (p. 27). -/
def language (M : TM k I Q Γ) : Language I :=
  {w | M.Accepts w}

/-- `M` halts on input `w` after exactly `t` moves: it makes `t` moves and then has no next
move. The time complexity of `M` (p. 30) is the maximum such `t` over inputs of length `n`. -/
def HaltsIn (M : TM k I Q Γ) (w : List I) (t : ℕ) : Prop :=
  ∃ D, M.trace w t = some D ∧ M.step D = none

end TM

end AHU.Models


