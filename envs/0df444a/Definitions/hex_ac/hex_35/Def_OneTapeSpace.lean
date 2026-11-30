-- Prove2me | Definitions.hex_ac.hex_35.Def_OneTapeSpace
-- name    : OneTapeSpace
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T17:40:11.213168+00:00
-- url     : https://prove2.me/theorems/ac353db3-063c-5cf9-9191-ea64a1995e8f
-- title:
--   One-writable-tape machines, space-bounded simulators, and the access condition (OpenAI two-fifths-space challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/OneTapeSpace.lean` (openai/math, result family 137), copied unchanged except that `import Mathlib` is narrowed to the Mathlib modules they use (each constant elaborates to the same term).
--
--   **The simulated machine**, p. 1: “The simulated machine is fixed and deterministic, with a finite state set and finite alphabet. It has one writable tape, indexed by the integers, with one head; a transition reads and writes the current cell and then moves that head by at most one position. A fixed number of additional read-only input heads may move by at most one position per step. All heads start at fixed origins. The writable tape initially contains the input in the usual fixed encoding, or is blank with the input on a separate read-only tape. The following uniform interface also permits other initial encodings. For the initial writable tape and for each read-only head, let a fixed tag $h$ identify its symbol source and starting origin. Write $\sigma_h(x, q)$ for the symbol at displacement $q$ from that origin on public input $x$. Tags for heads on the same tape refer to the same underlying contents, with the corresponding coordinate shifts. These symbol functions are fixed independently of every cap.”
--
--   This is `Single X`, over an input alphabet `X`: finitely many states `Q`, a finite alphabet `A`, a start state, a Boolean `halted` flag on states, a number `heads` of read-only heads, a `program` taking the state, the symbol under the writable head and the symbols under the read-only heads to a new state, a written symbol, a move of the writable head and a move of each read-only head (each move is left, none or right), and a `sensor` function giving, for every input word $x$, every tag $h$ (`Single.Tag`: either `none`, meaning the writable tape, or one of the read-only heads) and every integer $q$, a symbol of `A`. All tags share the alphabet `A`; the sensor values for different tags are arbitrary and independent. The initial writable tape holds `sensor x none q` at cell $q$, and all heads start at $0$. In a halting state nothing changes (`Single.move`), so halting states are absorbing. `Single.atTime x n` is the configuration after $n$ steps and `Single.outcome x n` is the pair of the state at time $n$ and its halting flag.
--
--   **The access condition**, p. 1: “Fix one deterministic accessor $\mathsf{Sym}$ and constants $C_0, C_1 \ge 1$. We say that the access condition holds for $(x, T)$ if, for every tag $h$ and integer $|q| \le T$, $\mathsf{Sym}(x, h, T, q)$ halts with $\sigma_h(x, q)$ using at most $C_0 \log^{C_1}(T+2)$ work-space bits. The program and constants are independent of $x, T, q$, with dependence allowed on the fixed machine and symbol interface. The condition covers every coordinate in the numerical range, including coordinates inspected by proposed local computations. A capped invocation assumes it only for its own pair $(x, T)$.”
--
--   This is `Single.Access A p q x T`: for every tag $h$ and every integer $l$ with $-T \le l \le T$ (`Single.Inside`) the accessor machine `A` (of type `Single.Sym`) halts with the symbol `sensor x h l` using at most $p \cdot (\log_2(T+2))^{q}$ work-space bits, for real numbers $p, q$ (the statements assume $p, q \ge 1$, and that the input alphabet `X` is finite). The accessor receives $T$, a number coding the tag (`Entry.code`, a bijection of the tags with an initial segment of $\mathbb N$ chosen without specification), the sign bit of $l$ (1 if $l < 0$) and $|l|$ as four further read-only binary words (`Single.arg`).
--
--   **The simulator and the accessor as machines**, p. 2: “The simulator is given the original input and a binary time cap $T$. The simulator and accessor use ordinary endmarked read-only access to the public input, with the input head confined between the endmarkers. The simulator’s output is the finite-control and halting outcome after at most $T$ simulated steps, with halting states made absorbing. Input storage is not charged to work space. The simulator does not have to store the entire final tape. All space bounds count bits; constants may depend on the fixed machine and accessor.”
--
--   Both are `TM X J Y`: finitely many states, finitely many two-way work tapes indexed by $\mathbb Z$ with finite alphabets and a blank symbol, a public input word over `X`, and a read-only binary word for each argument index in `J`. Each input word has its own head, which sees a left endmarker at position $0$, the letters at positions $1, \dots, n$ and a right endmarker at $n+1$ and never leaves that range. A transition table takes the state, the symbols under the input heads and under the work heads to either an output in `Y` (halting) or a new state, a move of every input head, and a written symbol and a move for every work head. A run is a finite sequence of steps ending at an output (`Runs`). A run starts in the initial configuration (`TM.initial`): the start state, every input head at position $0$, and every work tape blank with its head at cell $0$. Binary words are written least significant bit first, with $0$ the empty word (`binaryIn`; `files` gives a public word with no arguments).
--
--   **Space.** A machine outputs $y$ on an input within $S$ bits (`TM.Within`) if there are, for every work tape, an interval $[-l_k, h_k]$ that contains the head of that tape in every configuration of a run ending in output $y$, with $\sum_k (l_k + h_k + 1) \cdot \mathrm{width}_k \le S$, where $\mathrm{width}_k$ is the number of bits needed to write one symbol of that tape's alphabet, at least $1$ (`TM.width`, `TM.Window.bits`). Only work tapes are charged; there is no time bound.
--
--   **Cost.** `Cost.Log T` is $\log_2(T+2)$ and `Cost.exponent` is $2/5$. The notation $\widetilde O$ of p. 2, “We write $\widetilde{O}(f(T))$ for $O(f(T)\log^C(T+2))$, with a fixed constant $C$”, is written out in the statements.
--
--   *Formalization note.* The paper says that tags for heads on the same tape refer to the same underlying contents, with coordinate shifts; the definitions have no notion of which heads share a tape and impose no such relation, so a theorem assuming only these definitions covers more symbol interfaces. Two remarks of the paper are not stated by this bundle or the statements: on the access condition, “Ordinary input access satisfies it for every cap by storing the requested coordinate and rescanning to that position or an endmarker” (p. 1) and “The ordinary one-sided one-tape decision model is included: the machine can enforce a left boundary, ordinary input symbols are obtained by rescanning, and acceptance or rejection is part of finite control” (p. 2).
-- source:
--   OpenAI, Simulating One-Tape Time in Two-Fifths-Power Space, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026/article.pdf, pp. 1–2, §1 (the simulated and simulating machine models, the access condition); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean (result family 137), Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.DeriveFintype

namespace OAI

/-! Finite-machine statements of the capped and unknown-time one-writable-tape
simulation theorem. Work space counts the bits in every visited writable cell;
public endmarked input tapes are read-only. -/

namespace Fifths

inductive Dir
  | L | N | R
  deriving DecidableEq

instance : Fintype Dir := ⟨{.L, .N, .R}, by intro d; cases d <;> simp⟩

namespace Dir
@[simp] def delta : Dir → ℤ
  | L => -1
  | N => 0
  | R => 1
end Dir

inductive Mark (A : Type)
  | left
  | sym (a : A)
  | right
  deriving DecidableEq, Fintype

namespace Mark
variable {A : Type}
def see (w : List A) : ℕ → Mark A
  | 0 => left
  | p+1 =>
    match w[p]? with
    | some a => sym a
    | none => right

def walk (w : List A) (p : ℕ) : Dir → ℕ
  | .N => p
  | .L => p - 1
  | .R => if w.length < p then p else p + 1
end Mark

inductive Runs {σ Y : Type} (f : σ → Y ⊕ σ) (P : σ → Prop) :
    σ → σ → Y → Prop
  | stop {s y} (ok : P s) (eqn : f s = Sum.inl y) : Runs f P s s y
  | step {s s' t y} (ok : P s) (eqn : f s = Sum.inr s')
      (tail : Runs f P s' t y) : Runs f P s t y

structure Inputs (X J : Type) where
  publicWord : List X
  arg : J → List Bool

structure Readers (J : Type) where
  px : ℕ := 0
  parg : J → ℕ := fun _ => 0

structure Reads (X J : Type) where
  sx : Mark X
  sarg : J → Mark Bool

structure Advances (J : Type) where
  dx : Dir := .N
  darg : J → Dir := fun _ => .N

namespace Readers
variable {X J : Type}
def home : Readers J := {}
def see (r : Readers J) (i : Inputs X J) : Reads X J :=
  ⟨Mark.see i.publicWord r.px, fun j => Mark.see (i.arg j) (r.parg j)⟩
def walk (r : Readers J) (i : Inputs X J) (a : Advances J) : Readers J :=
  ⟨Mark.walk i.publicWord r.px a.dx, fun j => Mark.walk (i.arg j) (r.parg j) (a.darg j)⟩
end Readers

structure Tape (A : Type) where
  pos : ℤ
  sym : ℤ → A

structure WriteMove (A : Type) where
  sym : A
  dir : Dir

namespace Tape
variable {A : Type}
def init (a : A) : Tape A := ⟨0, fun _ => a⟩
def see (w : Tape A) : A := w.sym w.pos
def perform (w : Tape A) (m : WriteMove A) : Tape A :=
  ⟨w.pos + m.dir.delta, Function.update w.sym w.pos m.sym⟩
end Tape

structure TAction (Q J K : Type) (W : K → Type) where
  next : Q
  advance : Advances J
  moves : ∀ k : K, WriteMove (W k)

structure TM (X J Y : Type) where
  Q : Type
  [finiteQ : Finite Q]
  K : Type
  [tapes : Fintype K]
  W : K → Type
  [symbols : ∀ k, Fintype (W k)]
  blank : ∀ k, W k
  start : Q
  table : Q → Reads X J → ((k : K) → W k) → Y ⊕ TAction Q J K W

attribute [instance] TM.finiteQ TM.tapes TM.symbols

namespace TM
variable {X J Y : Type} (M : TM X J Y)

structure Cfg where
  state : M.Q
  ro : Readers J
  work : ∀ k, Tape (M.W k)

def initial : M.Cfg :=
  ⟨M.start, .home, fun k => .init (M.blank k)⟩

def step (i : Inputs X J) (s : M.Cfg) : Y ⊕ M.Cfg :=
  match M.table s.state (s.ro.see i) (fun k => (s.work k).see) with
  | Sum.inl y => .inl y
  | Sum.inr a =>
    .inr ⟨a.next, s.ro.walk i a.advance, fun k => (s.work k).perform (a.moves k)⟩

structure Window where
  l : M.K → ℕ
  h : M.K → ℕ

def width (k : M.K) : ℕ := max 1 (Fintype.card (M.W k) - 1).size

namespace Window
variable {M}
def ok (w : M.Window) (s : M.Cfg) : Prop :=
  ∀ k, -(w.l k : ℤ) ≤ (s.work k).pos ∧ (s.work k).pos ≤ (w.h k : ℤ)
open BigOperators
def bits (w : M.Window) : ℕ :=
  ∑ k, (w.l k + w.h k + 1) * M.width k
end Window

def Within (i : Inputs X J) (y : Y) (S : ℕ) : Prop :=
  ∃ w : M.Window, w.bits ≤ S ∧ ∃ t, Runs (M.step i) w.ok M.initial t y
end TM

end Fifths

namespace Fifths

structure SingleAct (Q A : Type) (r : ℕ) where
  out : Q
  write : WriteMove A
  others : Fin r → Dir

structure Single (X : Type) where
  Q : Type
  [states : Fintype Q]
  A : Type
  [symbols : Fintype A]
  beginState : Q
  halted : Q → Bool
  heads : ℕ
  program : Q → A → (Fin heads → A) → SingleAct Q A heads
  sensor : List X → Option (Fin heads) → ℤ → A

attribute [instance] Single.states Single.symbols

namespace Single
variable {X : Type} (M : Single X)
instance : Nonempty M.A := ⟨M.sensor [] none 0⟩
instance : Nonempty M.Q := ⟨M.beginState⟩
abbrev Tag := Option (Fin M.heads)

structure At where
  state : M.Q
  tape : Tape M.A
  ro : Fin M.heads → ℤ

def move (q : M.Q) (s : M.A) (r : Fin M.heads → M.A) :
    SingleAct M.Q M.A M.heads :=
  if M.halted q then
    ⟨q,⟨s,.N⟩,fun _ => .N⟩
  else M.program q s r

def initial (x : List X) : M.At :=
  ⟨M.beginState,⟨0,M.sensor x none⟩, fun _ => 0⟩

def next (x : List X) (s : M.At) : M.At :=
  let t := M.move s.state s.tape.see (fun i => M.sensor x (some i) (s.ro i))
  ⟨t.out,s.tape.perform t.write,fun i => s.ro i + (t.others i).delta⟩

def atTime (M : Single X) (x : List X) : ℕ → M.At :=
  Nat.rec (M.initial x) (fun _ s => M.next x s)

abbrev Outcome := M.Q × Bool
def finish (q : M.Q) : M.Outcome :=
  (q, M.halted q)
def outcome (x : List X) (n : ℕ) : M.Outcome :=
  M.finish (M.atTime x n).state

def Inside (t : ℕ) (q : ℤ) : Prop := -(t:ℤ) ≤ q ∧ q ≤ (t:ℤ)
end Single

end Fifths

namespace Fifths

namespace Entry
noncomputable def code {A : Type} [Fintype A] (a : A) : ℕ :=
  (Fintype.equivFin A a).val
end Entry

def binaryIn {X J : Type} (pub : List X) (f : J → ℕ) : Inputs X J :=
  ⟨pub, fun j => (f j).bits⟩

def files {X : Type} (x : List X) : Inputs X Empty :=
  ⟨x, Empty.elim⟩

namespace Single
open Entry
variable {X : Type} (M : Single X)

inductive Arg
  | cap | tag | minus | magnitude
  deriving DecidableEq

instance : Fintype Arg :=
  ⟨{.cap, .tag, .minus, .magnitude}, by intro a; cases a <;> simp⟩
abbrev Sym := TM X Arg M.A

noncomputable def arg (T : ℕ) (h : M.Tag) (p : ℤ) : Arg → ℕ
  | .cap => T
  | .tag => code h
  | .minus => (decide (p < 0)).toNat
  | .magnitude => p.natAbs
end Single

namespace Cost
noncomputable def Log (T : ℕ) := Real.log (T+2 : ℝ) / Real.log 2
noncomputable def exponent := (2:ℝ)/5
end Cost

namespace Single
open Cost
variable {X : Type} (M : Single X)
def Access (A : M.Sym) (p q : ℝ) (x : List X) (T : ℕ) : Prop :=
  ∀ (h : M.Tag) (l : ℤ), Inside T l →
    ∃ s : ℕ, (s:ℝ) ≤ p * (Log T)^q ∧
      A.Within (binaryIn x (M.arg T h l)) (M.sensor x h l) s
end Single

end Fifths

end OAI


