-- Prove2me | Definitions.hex_81.hex_8d.Def_FaginSpectra_TM
-- name    : FaginSpectra_TM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:47.565234+00:00
-- url     : https://prove2.me/theorems/818db56d-1947-5f17-a994-892c0526d3d9
-- title:
--   Multi-tape (non)deterministic Turing machines of Section 3: moves, acceptance within $t$ steps / space $s$, operating in time $T$ / tape $S$
-- statement:
--   An $m$-tape nondeterministic Turing machine $\langle K,\Gamma,B,\Sigma,\delta,q_0,q_A,q_R\rangle$ ($m\ge1$): finite sets of states $K$ and tape symbols $\Gamma$, a blank $B$, input symbols $\Sigma\subseteq\Gamma\setminus\{B\}$, and a table $\delta$ assigning to every non-final state and tuple of scanned symbols a nonempty set of moves $\langle p;a_1,\dots,a_m;T_1,\dots,T_m\rangle$ with every $a_j\ne B$. It is deterministic when every such set is a singleton. An instantaneous description records the state, the visited portion of each tape and the head positions. A move prints $a_j$ on the scanned square of tape $j$ (extending the visited portion when the head is on the first unvisited square), moves head $j$ right, or left provided it is not on the first square, and is impossible from $q_A$ and $q_R$. The input $w$ starts on tape 1, other tapes empty, heads on square 1. $M$ accepts $w$ within $t$ steps if some computation of $n\le t$ moves from $\bar w$ ends in $q_A$; within space $s$ if some accepting computation keeps every head on squares $\le s$. $A_M$ is the set of accepted words. $M$ operates in time $T$ (tape $S$) if every accepted word of length $l$ is accepted within $T(l)$ steps (space $S(l)$). `NRecTime`, `DRecTime`, `NRecTime1`, `DRecTime1`, `DRecTape1`: recognizable by a (non)deterministic multi-tape / one-tape machine in time $T$ or tape $S$.
--
--   **Formalization Note** Encodings: the input alphabet is a type mapped injectively into $\Gamma\setminus\{B\}$; $\delta$ is total on $K\times\Gamma^m$ but its values at $q_A,q_R$ are never used; head positions are 0-based ($i_j-1$). The space condition allows a computation of $0$ moves (the page says 'some positive integer $n$'); this differs only for machines with $q_0=q_A$, which accept every word. The public Cslib multi-tape machines (`Cslib_254e30e_…_MultiTape_Nondeterministic`) were not reused: they have a read-only input tape and a write-only output tape, no accepting/rejecting final states, and time bounds on every computation path, unlike Section 3.
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Multi-tape nondeterministic Turing machine (Section 3, PDF 8-9), pp. 49-50 (PDF 8-9)

import Mathlib

set_option autoImplicit false

/-!
# Multi-tape Turing machines of Section 3 (Fagin 1974, pp. 49–50, PDF 8–9)

An `m`-tape nondeterministic Turing machine `⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩`: one-way infinite
tapes, the input on tape 1, the machine never prints a blank, a move to the left from the first
square is impossible (the machine halts without accepting), and the final states `q_A`, `q_R`
have no moves. Time and space are counted on an accepting computation, and "operates in time
`T`" constrains accepted words only.

Conventions (encodings of the page's notions).
* Tapes are indexed by `Fin m`; tape `⟨0, _⟩` is the paper's tape 1.
* The input alphabet `Σ` is a type `α`, mapped injectively into `Γ ∖ {B}` by `inp`.
* `δ` is a function on all of `K × Γ^m`; its values at `q_A`, `q_R` are never used, because a
  step requires the current state to differ from `q_A` and `q_R`.
* Head positions are `0`-based: `head j = i_j − 1` for the paper's `1 ≤ i_j ≤ len(αʲ) + 1`.
  The scanned symbol at position `len(αʲ)` (the first unvisited square) is the blank.
-/

namespace FaginSpectra

/-- Head movement: left or right. -/
inductive Dir
  | L
  | R
  deriving DecidableEq

/-- An `m`-tape nondeterministic Turing machine with input alphabet `α` (p. 49). -/
structure NTM (α : Type) where
  /-- the number of tapes -/
  m : ℕ
  /-- there is an input tape -/
  one_le_m : 1 ≤ m
  /-- the states `K` -/
  K : Type
  /-- the tape symbols `Γ` -/
  Γ : Type
  [finK : Finite K]
  [finΓ : Finite Γ]
  /-- the blank `B ∈ Γ` -/
  B : Γ
  /-- the input symbols `Σ ⊆ Γ ∖ {B}` -/
  inp : α → Γ
  inp_injective : Function.Injective inp
  inp_ne_blank : ∀ a, inp a ≠ B
  /-- initial, accepting final and rejecting final state -/
  q0 : K
  qA : K
  qR : K
  /-- the table of transitions: a set of moves `⟨p; a₁…a_m; T₁…T_m⟩` -/
  δ : K → (Fin m → Γ) → Set (K × (Fin m → Γ) × (Fin m → Dir))
  /-- `δ` takes nonempty values on `(K − {q_A, q_R}) × Γ^m` -/
  δ_nonempty : ∀ q, q ≠ qA → q ≠ qR → ∀ s, (δ q s).Nonempty
  /-- the machine cannot print a blank -/
  δ_no_blank : ∀ q s x, x ∈ δ q s → ∀ j, x.2.1 j ≠ B

attribute [instance] NTM.finK NTM.finΓ

namespace NTM

variable {α : Type}

/-- `M` is deterministic (p. 49): every value of `δ` on `(K − {q_A, q_R}) × Γ^m` is a
singleton. -/
def IsDeterministic (M : NTM α) : Prop :=
  ∀ q, q ≠ M.qA → q ≠ M.qR → ∀ s, (M.δ q s).Subsingleton

/-- An instantaneous description `⟨q; α¹, …, αᵐ; i₁, …, i_m⟩` (p. 49): the state, the visited
(nonblank) portion of each tape, and the `0`-based head positions. -/
structure ID (M : NTM α) where
  q : M.K
  tape : Fin M.m → List M.Γ
  head : Fin M.m → ℕ

/-- The symbol scanned on tape `j`: `(αʲ)_{i_j}`, the blank on the first unvisited square. -/
def ID.scan {M : NTM α} (I : M.ID) (j : Fin M.m) : M.Γ := (I.tape j).getD (I.head j) M.B

/-- Printing `a` on square `i` (`0`-based) of the visited portion `l`: the square is overwritten,
or, when `i = len l`, the visited portion grows by one square (conditions 1–3, p. 49). -/
def writeAt {Γ : Type} (l : List Γ) (i : ℕ) (a : Γ) : List Γ :=
  if i < l.length then l.set i a else l ++ [a]

/-- `I'` results from `I` by the move `x = ⟨p; a₁…a_m; T₁…T_m⟩` (conditions 1–5, pp. 49–50):
state `p`, `a_j` printed on the scanned square of tape `j`, head `j` moved right, or left when
it is not on the first square. -/
def Moves (M : NTM α) (I : M.ID) (x : M.K × (Fin M.m → M.Γ) × (Fin M.m → Dir))
    (I' : M.ID) : Prop :=
  I'.q = x.1 ∧ ∀ j, I'.tape j = writeAt (I.tape j) (I.head j) (x.2.1 j) ∧
    (x.2.2 j = Dir.R → I'.head j = I.head j + 1) ∧
    (x.2.2 j = Dir.L → I.head j ≠ 0 ∧ I'.head j + 1 = I.head j)

/-- `I →_M I'` (p. 49): `I` is not in a final state and `I'` results from `I` by a move of
`δ(q; scanned symbols)`. -/
def Step (M : NTM α) (I I' : M.ID) : Prop :=
  I.q ≠ M.qA ∧ I.q ≠ M.qR ∧ ∃ x ∈ M.δ I.q I.scan, M.Moves I x I'

/-- The initial description `w̄ = ⟨q₀; w, Λ, …, Λ; 1, …, 1⟩` (p. 50). -/
def init (M : NTM α) (w : List α) : M.ID where
  q := M.q0
  tape := fun j => if j.val = 0 then w.map M.inp else []
  head := fun _ => 0

/-- A computation of `n` moves: `I 0 →_M I 1 →_M ⋯ →_M I n`. -/
def IsRun (M : NTM α) (n : ℕ) (I : Fin (n + 1) → M.ID) : Prop :=
  ∀ k : Fin n, M.Step (I k.castSucc) (I k.succ)

/-- `M` accepts `w` within `t` steps (display (2), p. 50): for some `n ≤ t` there is a
computation `I₁ = w̄ →_M ⋯ →_M I_{n+1}` with `I_{n+1}` accepting. -/
def AcceptsWithin (M : NTM α) (w : List α) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ I : Fin (n + 1) → M.ID, I 0 = M.init w ∧ (I (Fin.last n)).q = M.qA ∧ M.IsRun n I

/-- `M` accepts `w` (p. 50): `w̄ →*_M I` for some accepting `I`. -/
def Accepts (M : NTM α) (w : List α) : Prop := ∃ t, M.AcceptsWithin w t

/-- `A_M`, the set of words accepted (recognized) by `M` (p. 50). -/
def lang (M : NTM α) : Set (List α) := {w | M.Accepts w}

/-- `M` accepts `w` within space `s` (p. 50): some accepting computation from `w̄` in which every
head position (`1`-based) is at most `s` in every description. -/
def AcceptsWithinSpace (M : NTM α) (w : List α) (s : ℕ) : Prop :=
  ∃ n, ∃ I : Fin (n + 1) → M.ID, I 0 = M.init w ∧ (I (Fin.last n)).q = M.qA ∧ M.IsRun n I ∧
    ∀ k p, (I k).head p + 1 ≤ s

/-- `M` operates in time `T` (p. 50): every accepted word of length `l` is accepted within
`T(l)` steps. -/
def OperatesInTime (M : NTM α) (T : ℕ → ℕ) : Prop :=
  ∀ w ∈ M.lang, M.AcceptsWithin w (T w.length)

/-- `M` operates in tape `S` (p. 50): every accepted word of length `l` is accepted within space
`S(l)`. -/
def OperatesInTape (M : NTM α) (S : ℕ → ℕ) : Prop :=
  ∀ w ∈ M.lang, M.AcceptsWithinSpace w (S w.length)

end NTM

/-- `A` is recognizable nondeterministically in time `T` (p. 50): `A = A_M` for a multi-tape
nondeterministic Turing machine `M` operating in time `T`. -/
def NRecTime {α : Type} (A : Set (List α)) (T : ℕ → ℕ) : Prop :=
  ∃ M : NTM α, M.OperatesInTime T ∧ M.lang = A

/-- `A` is recognizable deterministically in time `T` (p. 50). -/
def DRecTime {α : Type} (A : Set (List α)) (T : ℕ → ℕ) : Prop :=
  ∃ M : NTM α, M.IsDeterministic ∧ M.OperatesInTime T ∧ M.lang = A

/-- `A` is recognized by a nondeterministic one-tape Turing machine in time `T`. -/
def NRecTime1 {α : Type} (A : Set (List α)) (T : ℕ → ℕ) : Prop :=
  ∃ M : NTM α, M.m = 1 ∧ M.OperatesInTime T ∧ M.lang = A

/-- `A` is recognized by a deterministic one-tape Turing machine in time `T`. -/
def DRecTime1 {α : Type} (A : Set (List α)) (T : ℕ → ℕ) : Prop :=
  ∃ M : NTM α, M.m = 1 ∧ M.IsDeterministic ∧ M.OperatesInTime T ∧ M.lang = A

/-- `A` is recognized by a deterministic one-tape Turing machine in tape `S`. -/
def DRecTape1 {α : Type} (A : Set (List α)) (S : ℕ → ℕ) : Prop :=
  ∃ M : NTM α, M.m = 1 ∧ M.IsDeterministic ∧ M.OperatesInTape S ∧ M.lang = A

end FaginSpectra


