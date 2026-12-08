-- Prove2me | Definitions.hex_ac.hex_7e.Def_AHU_Hierarchy_NDTM
-- name    : AHU_Hierarchy_NDTM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:22:33.186881+00:00
-- url     : https://prove2.me/theorems/ac7ea860-b126-56d5-948d-a773ee64e814
-- title:
--   Multitape Turing machines (DTMs) and their space and time complexity (§1.6, §10.1)
-- statement:
--   A $k$-tape Turing machine $M=(Q,T,I,\delta,b,q_0,q_f)$ has finite sets of states $Q$ and tape symbols $T$, input symbols $I\subseteq T$, a blank $b\in T-I$, an initial state $q_0$, a final state $q_f$ and a next-move function $\delta$ from $Q\times T^k$ to subsets of $Q\times(T\times\{L,R,S\})^k$; it is a **DTM** when every $\delta(q,X_1,\dots,X_k)$ has at most one element. The tapes are infinite to the right; initially the input is on the first tape from the leftmost cell, every other cell is blank, all heads are at the left ends and the state is $q_0$. $M$ **accepts** $w$ if it can reach an ID with state $q_f$.
--
--   The **space complexity** $S(n)$ of a DTM is the maximum, over all inputs of length $n$, of the number of cells scanned on any one tape, the input tape included (pp. 30–31; footnote p. 408); the **time complexity** $T(n)$ is the maximum number of moves on an input of length $n$ (p. 30). Both are $\infty$ where the book calls them undefined. In the sense of p. 367, $M$ is **of space complexity $S(n)$** if every accepted input of length $n$ has an accepting sequence of moves scanning at most $S(n)$ different cells on any one tape. Space-constructibility (pp. 368–369) is not defined here: it is the shared definition `AHU.NPComplete.SpaceConstructible`, which this module imports.
--
--   **Formalization Note** The input alphabet is a type `I` embedded injectively in `T`; tapes are numbered $0,\dots,k-1$ ($k\ge1$), tape $0$ holds the input; cells are numbered from $0$. A left move on the leftmost cell leaves the head there (the book does not specify this case). Because heads start on cell $0$ and move one cell at a time, the cells scanned on a tape are $0,\dots,h$ with $h$ the largest head position, so the number of cells scanned is $h+1$. This duplicates the unpublished draft `AHU.NPComplete.NDTM` of chunk 10, since drafts cannot import drafts.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Section 1.6, pp. 26–31, and Section 10.1, pp. 365–369

import Mathlib
import Definitions.hex_dc.hex_e6.Def_AHU_NPComplete_SpaceConstructible

/-!
Multitape Turing machines with their space and time complexity — Aho, Hopcroft & Ullman,
*The Design and Analysis of Computer Algorithms* (1974), §1.6, pp. 26–31, and §10.1,
pp. 365–367, as used in Chapter 11 (pp. 407–408).  Space-constructibility (pp. 368–369) is the
shared definition `AHU.NPComplete.SpaceConstructible`, imported here.

A `k`-tape (nondeterministic) Turing machine `M = (Q, T, I, δ, b, q₀, q_f)` (pp. 26, 365) has
finite sets of states `Q` and tape symbols `T`, input symbols `I ⊆ T`, a blank `b ∈ T − I`, an
initial state `q₀`, a final (accepting) state `q_f`, and a next-move function `δ` from
`Q × Tᵏ` to subsets of `Q × (T × {L, R, S})ᵏ`.  The tapes are infinite to the right.  In one move,
from state `q` scanning `X₁, …, Xₖ`, the machine picks `(r, (Y₁, D₁), …, (Yₖ, Dₖ)) ∈ δ(q, X₁, …, Xₖ)`,
enters `r`, prints `Yᵢ` over `Xᵢ` and moves head `i` in direction `Dᵢ`.  Initially the input is on
the first tape from the leftmost cell, all other cells are blank, all heads are at the left ends
and the state is `q₀`.  `M` accepts `w` if it can reach an ID with state `q_f`.  A DTM is a machine
with at most one choice of next move in every situation (p. 366).

Space is counted on every tape, the input tape included (footnote, p. 408).

Conventions.  The input alphabet is a type `I` embedded in `T` by the injective map `inp`; tapes
are numbered `0, …, k-1` (`k ≥ 1`), tape `0` holding the input; cells are numbered `0, 1, 2, …`.
The book does not say what a left move on the leftmost cell does; here the head stays there.
Since every head starts on cell `0` and moves by at most one cell, the cells a head has scanned
form the interval `0, …, h` where `h` is the largest position reached; so "number of cells scanned
on a tape" is `h + 1`.

This module duplicates (in `AHU.Hierarchy`) the machine model drafted in chunk `10-np-complete`
(`AHU.NPComplete.NDTM`), which is not published; drafts cannot import drafts.
-/

namespace AHU.Hierarchy

open scoped ENNReal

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

/-- A `k`-tape Turing machine with input alphabet `I` (pp. 26, 365); deterministic when
`IsDeterministic` holds. -/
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

/-- An instantaneous description (ID): the state, the contents of every tape (cell `j` of tape `i`
holds `tape i j`) and the position of every head. -/
structure NDTM.ID (M : NDTM I) where
  state : M.Q
  tape : Fin M.k → ℕ → M.T
  head : Fin M.k → ℕ

/-- One move `C ⊢ D` of `M` (pp. 29, 366). -/
def NDTM.Step (M : NDTM I) (C D : M.ID) : Prop :=
  ∃ r ∈ M.δ C.state (fun i => C.tape i (C.head i)),
    D.state = r.1 ∧
    (∀ i, D.tape i = Function.update (C.tape i) (C.head i) (r.2 i).1) ∧
    (∀ i, D.head i = (r.2 i).2.move (C.head i))

/-- The input tape: the input symbols of `w` in cells `0, …, |w|-1`, blanks after. -/
def NDTM.inputTape (M : NDTM I) (w : List I) (j : ℕ) : M.T :=
  match w[j]? with
  | some a => M.inp a
  | none => M.blank

/-- The initial ID on input `w` (p. 27): state `q₀`, `w` on tape `0`, every other tape blank, all
heads on cell `0`. -/
def NDTM.initID (M : NDTM I) (w : List I) : M.ID where
  state := M.q0
  tape := fun i => if i.val = 0 then M.inputTape w else fun _ => M.blank
  head := fun _ => 0

/-- `C ⊢* D`. -/
def NDTM.Reaches (M : NDTM I) : M.ID → M.ID → Prop :=
  Relation.ReflTransGen M.Step

/-- `C` reaches `D` in exactly `t` moves. -/
def NDTM.StepsIn (M : NDTM I) : ℕ → M.ID → M.ID → Prop
  | 0, C, D => C = D
  | t + 1, C, D => ∃ E, M.Step C E ∧ M.StepsIn t E D

/-- `M` accepts `w` (pp. 30, 366): from the initial ID it can reach an ID with state `q_f`. -/
def NDTM.Accepts (M : NDTM I) (w : List I) : Prop :=
  ∃ D, M.Reaches (M.initID w) D ∧ D.state = M.qf

/-- The language `L(M)` accepted by `M`. -/
def NDTM.language (M : NDTM I) : Set (List I) :=
  {w | M.Accepts w}

/-- `M` is deterministic (a DTM): at most one choice of next move in every situation. -/
def NDTM.IsDeterministic (M : NDTM I) : Prop :=
  ∀ q s, (M.δ q s).Subsingleton

/-- The number of cells scanned on any one tape while processing `w` (in `ℕ∞`, `⊤` when a head
moves indefinitely to the right): the supremum over reachable IDs and tapes of (head position
`+ 1`). -/
noncomputable def NDTM.spaceOn (M : NDTM I) (w : List I) : ℕ∞ :=
  ⨆ (D : M.ID) (_ : M.Reaches (M.initID w) D) (i : Fin M.k), ((D.head i + 1 : ℕ) : ℕ∞)

/-- The space complexity `S(n)` (pp. 30–31): the maximum, over all inputs of length `n`, of the
cells scanned on any one tape (`⊤` where the book's `S(n)` is undefined). -/
noncomputable def NDTM.spaceComplexity (M : NDTM I) (n : ℕ) : ℕ∞ :=
  ⨆ (w : List I) (_ : w.length = n), M.spaceOn w

/-- The number of moves made by `M` on input `w` (`⊤` if it does not halt). -/
noncomputable def NDTM.timeOn (M : NDTM I) (w : List I) : ℕ∞ :=
  ⨆ (t : ℕ) (_ : ∃ D, M.StepsIn t (M.initID w) D), (t : ℕ∞)

/-- The time complexity `T(n)` (p. 30): the maximum number of moves made on any input of length
`n` (`⊤` where the book's `T(n)` is undefined). -/
noncomputable def NDTM.timeComplexity (M : NDTM I) (n : ℕ) : ℕ∞ :=
  ⨆ (w : List I) (_ : w.length = n), M.timeOn w

/-- The cells of tape `i` scanned during the sequence of moves `C 0 ⊢ C 1 ⊢ ⋯ ⊢ C q`. -/
def NDTM.scannedCells (M : NDTM I) (C : ℕ → M.ID) (q : ℕ) (i : Fin M.k) : Finset ℕ :=
  (Finset.range (q + 1)).image (fun t => (C t).head i)

/-- p. 367: `M` is of space complexity `S(n)` in the sense of §10.1: every accepted input `w` has
a sequence of moves from the initial ID to an ID with state `q_f` in which at most `S(|w|)`
different cells are scanned on any one tape. -/
def NDTM.HasSpaceComplexity (M : NDTM I) (S : ℕ → ℕ) : Prop :=
  ∀ w ∈ M.language, ∃ (q : ℕ) (C : ℕ → M.ID),
    C 0 = M.initID w ∧ (∀ t < q, M.Step (C t) (C (t + 1))) ∧ (C q).state = M.qf ∧
    ∀ i, (M.scannedCells C q i).card ≤ S w.length

end AHU.Hierarchy


