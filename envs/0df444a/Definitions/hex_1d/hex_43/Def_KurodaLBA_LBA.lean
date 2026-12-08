-- Prove2me | Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA
-- name    : KurodaLBA_LBA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:48.308469+00:00
-- url     : https://prove2.me/theorems/1d43f44c-df18-545c-81f4-fbfa9928e1e4
-- title:
--   Linear-bounded automata (marker model), computations, accepted and rejected languages
-- statement:
--   A **linear-bounded automaton** $M=(\Sigma,V,s_0,\Phi,\mu)$ over a finite vocabulary $V$ (the type `Γ`) has a finite set of states $\Sigma$, an initial state $s_0$, a set of final states $\Phi\subseteq\Sigma$ and a multivalued behavior function $\mu$ assigning to each pair $(a,s)$ with $a\in V'=V\cup\{\#\}$ a nonempty set of moves $(a',s',k)$, $k\in\{-1,0,1\}$; moves on the boundary symbol $\#$ never rewrite it. $M$ is **deterministic** if every $\mu(a,s)$ is a single move.
--
--   On input $x\in V^*$ the tape holds $\#x\#$; $M$ starts on the left $\#$ in state $s_0$; a move $(a',s',k)$ prints $a'$ in the scanned square, enters $s'$ and moves $k$ squares. A computation ends when the head leaves the tape, off the left end or off the right end. $x$ is **accepted** if some computation ends off the right end in a final state; $x$ is **rejected** if some computation never ends, or ends off the left end, or ends off the right end in a nonfinal state.
--
--   **Formalization Note** $V'$ is `Option Γ` with `none` = $\#$. Configurations are (state, tape, scanned position); `Step` is a move that keeps the head on the tape and `ExitsOff c D s` a move from `c` that leaves the tape at end `D` in state `s`. "Never ends" is an infinite sequence of moves from the initial configuration (`RunsForever`). The behavior function is required to be nonempty-valued (a multivalued function), so a computation can only end by leaving the tape.
-- source:
--   Kuroda, Inform. Control 7 (1964), Section 0, p. 208-209

import Mathlib

/-!
Linear-bounded automata — Kuroda, Inform. Control 7 (1964), Section 0, p. 208-209 (Myhill's
model with boundary markers, made possibly nondeterministic on p. 209).

An automaton `(Σ, V, s₀, Φ, μ)` over the finite tape vocabulary `Γ` (= `V`) has a finite set of
states `Q` (= `Σ`), an initial state `s₀`, final states `Φ ⊆ Q`, and a behavior relation
`μ ⊆ (V' × Σ) × (V' × Σ × {−1, 0, 1})` where `V' = V ∪ {#}`; here `V'` is `Option Γ` with
`none` the boundary symbol `#`.  The behavior is multivalued (every pair `(a, s)` has at least
one move; deterministic = exactly one move) and never overwrites `#`.

On input `x ∈ Γ*` the tape is `#x#` (positions `0 … |x|+1`); the automaton starts on the left
`#` in state `s₀`; a move `(a', s', k) ∈ μ(a, s)` prints `a'`, enters `s'` and moves `k` squares.
A computation ends when the head leaves the tape: off the left end (position `−1`) or off the
right end (position `|x| + 2`).
-/

namespace KurodaLBA

/-- Head displacement `k ∈ {−1, 0, 1}` of a move. -/
inductive Dir
  | left
  | stay
  | right
  deriving DecidableEq

/-- The displacement `−1, 0, 1` of a move. -/
def Dir.toInt : Dir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- The two ends of the tape, `D ∈ {L, R}` (p. 214). -/
inductive Side
  | L
  | R
  deriving DecidableEq

/-- A (possibly nondeterministic) linear-bounded automaton over the tape vocabulary `Γ`
(p. 208-209).  `none : Option Γ` is the boundary symbol `#`. -/
structure LBA (Γ : Type) where
  /-- the set of states `Σ` -/
  Q : Type
  /-- `Σ` is finite -/
  [instFintypeQ : Fintype Q]
  /-- the initial state `s₀` -/
  s₀ : Q
  /-- the set `Φ ⊆ Σ` of final states -/
  final : Set Q
  /-- the (multivalued) behavior function: `μ a s` is the set of moves `(a', s', k)` -/
  μ : Option Γ → Q → Set (Option Γ × Q × Dir)
  /-- the behavior function is defined everywhere (at least one move for each `(a, s)`) -/
  μ_nonempty : ∀ a s, (μ a s).Nonempty
  /-- the boundary symbol is never rewritten: `(a, s', k) ∈ μ(#, s)` implies `a = #` -/
  μ_boundary : ∀ s m, m ∈ μ none s → m.1 = none

attribute [instance] LBA.instFintypeQ

variable {Γ : Type}

/-- `M` is deterministic (Myhill's linear-bounded automaton, p. 208): the behavior function is
single-valued. -/
def LBA.Deterministic (M : LBA Γ) : Prop :=
  ∀ a s, ∃ m, M.μ a s = {m}

/-- A configuration: the current state, the tape contents `#…#`, and the scanned square. -/
structure LBA.Cfg (M : LBA Γ) where
  /-- current state -/
  state : M.Q
  /-- tape contents (including both boundary squares) -/
  tape : List (Option Γ)
  /-- scanned square, `0`-based from the left boundary -/
  pos : ℕ

/-- The initial configuration on input `x`: tape `#x#`, scanning the left `#` in state `s₀`. -/
def LBA.init (M : LBA Γ) (x : List Γ) : M.Cfg :=
  ⟨M.s₀, none :: (x.map some ++ [none]), 0⟩

/-- One move of `M` that keeps the head on the tape. -/
def LBA.Step (M : LBA Γ) (c c' : M.Cfg) : Prop :=
  ∃ h : c.pos < c.tape.length, ∃ m ∈ M.μ (c.tape[c.pos]'h) c.state,
    c'.state = m.2.1 ∧ c'.tape = c.tape.set c.pos m.1 ∧
      (c'.pos : ℤ) = (c.pos : ℤ) + m.2.2.toInt ∧ c'.pos < c.tape.length

/-- `c` is reachable from the initial configuration on input `x` by finitely many moves. -/
def LBA.Reaches (M : LBA Γ) (x : List Γ) (c : M.Cfg) : Prop :=
  Relation.ReflTransGen M.Step (M.init x) c

/-- From configuration `c`, one move takes the head off end `D` of the tape (to position `−1`
for `D = L`, to position `|tape|` for `D = R`) and enters state `s`: the computation ends. -/
def LBA.ExitsOff (M : LBA Γ) (c : M.Cfg) (D : Side) (s : M.Q) : Prop :=
  ∃ h : c.pos < c.tape.length, ∃ m ∈ M.μ (c.tape[c.pos]'h) c.state, m.2.1 = s ∧
    match D with
    | .L => (c.pos : ℤ) + m.2.2.toInt = -1
    | .R => (c.pos : ℤ) + m.2.2.toInt = (c.tape.length : ℤ)

/-- `M` has a computation on input `x` that never ends (an infinite sequence of moves from the
initial configuration). -/
def LBA.RunsForever (M : LBA Γ) (x : List Γ) : Prop :=
  ∃ f : ℕ → M.Cfg, f 0 = M.init x ∧ ∀ n, M.Step (f n) (f (n + 1))

/-- The language accepted by `M` (p. 209): the strings `x ∈ Γ*` for which some computation ends
off the right end of the tape in a final state. -/
def LBA.accepted (M : LBA Γ) : Language Γ :=
  {x | ∃ c, M.Reaches x c ∧ ∃ s ∈ M.final, M.ExitsOff c .R s}

/-- The language rejected by `M` (p. 209): the strings `x ∈ Γ*` for which some computation never
ends, or ends off the left end of the tape, or ends off the right end in a nonfinal state. -/
def LBA.rejected (M : LBA Γ) : Language Γ :=
  {x | M.RunsForever x ∨
    ∃ c, M.Reaches x c ∧ ((∃ s, M.ExitsOff c .L s) ∨ ∃ s ∉ M.final, M.ExitsOff c .R s)}

end KurodaLBA


