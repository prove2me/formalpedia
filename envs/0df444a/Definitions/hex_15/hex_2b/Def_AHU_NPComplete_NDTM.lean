-- Prove2me | Definitions.hex_15.hex_2b.Def_AHU_NPComplete_NDTM
-- name    : AHU_NPComplete_NDTM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:04.828177+00:00
-- url     : https://prove2.me/theorems/152b0706-6f17-5c5f-a8df-0253775ada7d
-- title:
--   Multitape nondeterministic Turing machines, moves, acceptance and determinism (§10.1)
-- statement:
--   A $k$-tape **nondeterministic Turing machine** (NDTM) $M=(Q,T,I,\delta,b,q_0,q_f)$ has finite sets of states $Q$ and tape symbols $T$, input symbols $I\subseteq T$, a blank $b\in T-I$, an initial state $q_0$, a final state $q_f$ and a next-move function $\delta$ from $Q\times T^k$ to subsets of $Q\times(T\times\{L,R,S\})^k$. The tapes are infinite to the right. An instantaneous description (ID) records the state, the tape contents and the head positions; $C\vdash D$ if $D$ results from $C$ by one choice $(r,(Y_1,D_1),\dots,(Y_k,D_k))\in\delta(q,X_1,\dots,X_k)$: enter $r$, print $Y_i$ over the scanned $X_i$, move head $i$ in direction $D_i$. Initially the input is on the first tape from the leftmost cell, every other cell is blank, all heads are at the left ends and the state is $q_0$. $M$ **accepts** $w$ if $q_0$'s initial ID on $w$ reaches, by $\vdash^*$, an ID with state $q_f$; $L(M)$ is the set of accepted strings. A **DTM** is an NDTM with at most one choice of next move in every situation.
--
--   **Formalization Note** The input alphabet is a type `I` embedded injectively in `T`; tapes are numbered $0,\dots,k-1$ ($k\ge1$), tape $0$ holding the input; cells are numbered from $0$. A left move on the leftmost cell leaves the head there (the book does not specify this case).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Section 10.1, pp. 365–366 (with Section 1.6, pp. 26–27, 30)

import Mathlib

/-!
Multitape nondeterministic Turing machines — Aho, Hopcroft & Ullman, *The Design and Analysis
of Computer Algorithms* (1974), §10.1, pp. 365–366, with the Turing machine of §1.6, pp. 26–27.

A `k`-tape NDTM `M = (Q, T, I, δ, b, q₀, q_f)` (p. 365) has finite sets of states `Q` and tape
symbols `T`, input symbols `I ⊆ T`, a blank `b ∈ T − I`, an initial state `q₀`, a final
(accepting) state `q_f`, and a next-move function `δ` mapping `Q × Tᵏ` to subsets of
`Q × (T × {L, R, S})ᵏ`.  The tapes are infinite to the right (p. 26).  In one move, from state
`q` scanning `X₁, …, Xₖ`, the machine picks an element `(r, (Y₁, D₁), …, (Yₖ, Dₖ))` of
`δ(q, X₁, …, Xₖ)`, enters `r`, prints `Yᵢ` over `Xᵢ` and moves the `i`th head in direction `Dᵢ`.
Initially the first tape holds the input, one symbol per cell from the leftmost cell, all other
cells are blank, all heads are at the left ends and the state is `q₀` (p. 27).  `M` accepts `w`
if from the initial ID it can reach an ID whose state is `q_f` (p. 366).  A DTM is an NDTM with
at most one choice of next move in every situation (p. 366).

Conventions.  The input alphabet is a type `I` embedded in `T` by the injective map `inp`; the
tapes are numbered `0, …, k-1` (`k ≥ 1`), tape `0` being the input tape; cells are numbered
`0, 1, 2, …` from the left end.  The book does not say what a left move at the left end does;
here the head stays on the leftmost cell (`Dir.move L 0 = 0`).
-/

namespace AHU.NPComplete

/-- Head directions `L` (left), `R` (right), `S` (stationary). -/
inductive Dir where
  | L
  | R
  | S
  deriving DecidableEq

/-- The new head position after a move in direction `d` from cell `h` (a left move at the left
end stays on cell `0`). -/
def Dir.move : Dir → ℕ → ℕ
  | .L, h => h - 1
  | .R, h => h + 1
  | .S, h => h

/-- A `k`-tape nondeterministic Turing machine with input alphabet `I` (p. 365). -/
structure NDTM (I : Type) where
  /-- the states `Q` -/
  Q : Type
  /-- the tape symbols `T` -/
  T : Type
  [instFintypeQ : Fintype Q]
  [instFintypeT : Fintype T]
  /-- the number `k ≥ 1` of tapes -/
  k : ℕ
  k_pos : 0 < k
  /-- the input symbols, `I ⊆ T` -/
  inp : I → T
  inp_injective : Function.Injective inp
  /-- the blank `b ∈ T − I` -/
  blank : T
  blank_ne_inp : ∀ a, inp a ≠ blank
  /-- the initial state `q₀` -/
  q0 : Q
  /-- the final (accepting) state `q_f` -/
  qf : Q
  /-- the next-move function `δ : Q × Tᵏ → 𝒫(Q × (T × {L, R, S})ᵏ)` -/
  δ : Q → (Fin k → T) → Set (Q × (Fin k → T × Dir))

attribute [instance] NDTM.instFintypeQ NDTM.instFintypeT

variable {I : Type}

/-- An instantaneous description (ID) of `M`: the state, the contents of every tape (cell `j`
of tape `i` holds `tape i j`) and the position of every head. -/
structure NDTM.ID (M : NDTM I) where
  state : M.Q
  tape : Fin M.k → ℕ → M.T
  head : Fin M.k → ℕ

/-- One move `C ⊢ D` of `M` (p. 366). -/
def NDTM.Step (M : NDTM I) (C D : M.ID) : Prop :=
  ∃ r ∈ M.δ C.state (fun i => C.tape i (C.head i)),
    D.state = r.1 ∧
    (∀ i, D.tape i = Function.update (C.tape i) (C.head i) (r.2 i).1) ∧
    (∀ i, D.head i = (r.2 i).2.move (C.head i))

/-- The input tape (tape `0`): the input symbols of `w` in cells `0, …, |w|-1`, blanks after. -/
def NDTM.inputTape (M : NDTM I) (w : List I) (j : ℕ) : M.T :=
  match w[j]? with
  | some a => M.inp a
  | none => M.blank

/-- The initial ID of `M` on input `w` (p. 27): state `q₀`, `w` on tape `0`, every other tape
blank, all heads on cell `0`. -/
def NDTM.initID (M : NDTM I) (w : List I) : M.ID where
  state := M.q0
  tape := fun i => if i.val = 0 then M.inputTape w else fun _ => M.blank
  head := fun _ => 0

/-- `C ⊢* D`: the reflexive-transitive closure of `⊢` (p. 366). -/
def NDTM.Reaches (M : NDTM I) : M.ID → M.ID → Prop :=
  Relation.ReflTransGen M.Step

/-- `M` accepts `w` (p. 366): some sequence of moves from the initial ID reaches an ID with the
final state `q_f`. -/
def NDTM.Accepts (M : NDTM I) (w : List I) : Prop :=
  ∃ D, M.Reaches (M.initID w) D ∧ D.state = M.qf

/-- The language `L(M)` accepted by `M` (p. 366). -/
def NDTM.language (M : NDTM I) : Language I :=
  {w | M.Accepts w}

/-- `M` is deterministic (a DTM, p. 365–366): in every situation there is at most one choice of
next move. -/
def NDTM.IsDeterministic (M : NDTM I) : Prop :=
  ∀ q s, (M.δ q s).Subsingleton

end AHU.NPComplete


