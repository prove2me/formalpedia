-- Prove2me | Definitions.hex_16.hex_1d.Def_LinearSAT_Models
-- name    : LinearSAT_Models
-- status  : Definition
-- author  : @kaoru123XD
-- created : 2026-12-19T01:01:04.153551+00:00
-- url     : https://prove2.me/theorems/161dad98-ace9-56de-8d10-ac20c02c9d7e
-- title:
--   Deterministic time with a choice of computational model
-- statement:
--   A **model** assigns each code $p$ a clock $F_p$ on finite bit strings and natural time budgets. Write $F(x,t)\downarrow b$ for a Boolean answer $b$ by time $t$. A missing answer means the budget has expired. A **stable** clock has no answer at zero and preserves any answer at all larger budgets. Divergence is allowed.
--
--   A clock $G$ **simulates** $F$ if some fixed integer $k\ge1$ satisfies, for every $x,t,b$,
--
--   $$
--   \begin{aligned}
--   F(x,t)\downarrow b &\Longrightarrow G(x,kt)\downarrow b,\\
--   G(x,t)\downarrow b &\Longrightarrow \exists u,\ F(x,u)\downarrow b .
--   \end{aligned}
--   $$
--
--   A model is **admissible** if every code has a stable clock simulated by some reference clock. The reference and $k$ may depend on the code. The reverse implication requires eventual agreement and imposes no time bound. Each reference starts afresh, charges one unit per step including the halt, and returns only the verdict. There are three ways to supply one.
--
--   1. A deterministic **multitape Turing machine** has finite control and work alphabet, a finite number of two-way work tapes, possibly zero, and a read-only input between end markers at $0$ and $n+1$ for $n=|x|$. State, heads and work symbols start at zero. A table entry for the scanned symbols and state gives one operation. It halts with a bit or updates the state, writes one symbol at each work head, moves each head at most one position and optionally emits a bit. The input head stays within the markers.
--   2. A **word RAM** uses the legal finite program and initial state of `LinearSAT.Machine`. Words have $w=B\lceil\log_2(n+2)\rceil$ bits for fixed $B\ge1$. Register zero holds $n$, other registers, work memory and the counter start at zero, and read-only input is packed high bit first with zero padding. One instruction costs one step.
--   3. A **machine with bounded local updates** fixes its own $B\ge1$ and the same width formula. Its control $h$ and cells $c_j$ for $j\in\mathbb N$ start empty. Each step reads the first at most $w$ bits of $h$ as an unsigned big-endian index $i$, zero if empty. Let $z$ be the singleton input bit at zero-based position $i$ or the empty string if absent. With $P(y)=1^{|y|}0y$ and $u_n$ the shortest binary expansion of $n$ with $u_0=0$, apply a fixed deterministic polynomial-time tape transducer to $P(u_n)P(h)P(c_i)P(z)$. It must compute a total function in time polynomial in its own input length. An empty output halts with false and a singleton halts with its bit. Otherwise discard two bits, replace $h$ by the next at most $2w$ bits and $c_i$ by the following at most $w$ bits. Ignore the rest, leave other cells unchanged and continue. The whole update counts as one step by convention.
--
--   For $T:\mathbb N\to\mathbb N$, membership $L\in\mathrm{DTIME}(T)$ in `LinearSAT.Models` means that some admissible model has a code $p$ and an integer $C\ge1$ such that every $x$ receives a verdict $b$ by $C(T(|x|)+1)$ with $b=1\iff x\in L$. Both the code and the bound are uniform over all inputs.
-- source:
--   Mission definition LinearSAT.Models, §Mathematical setting. The simulation criterion and the bounded local updates are conventions of this mission. For historical context on cost models see S. A. Cook and R. A. Reckhow, Time bounded random access machines, JCSS 7 (1973), 354–375. https://doi.org/10.1016/S0022-0000(73)80029-7 TCS500 Atlas, Group A, Computation.lean, AtlasA.pack, pair, codeNat, Class, P, NP, FP, Reduction and CompleteNP. https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d Václav Rozhoň, TCS500 Atlas, edition 59bcdc22, Group A, RAM.lean, AtlasA.RAM.BF, BF.enc, BF.val, restricted, step, packed and run. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

namespace LinearSAT.Models
open AtlasA

abbrev Clock := Bits → Nat → Option Bool

structure Model where
  Code : Type
  run : Code → Clock

def Stable (F : Clock) : Prop :=
  (∀ x, F x 0 = none) ∧
  ∀ x t u b, t ≤ u → F x t = some b → F x u = some b

def Simulates (source target : Clock) : Prop :=
  ∃ k : Nat, 0 < k ∧
    (∀ x t b, source x t = some b → target x (k * t) = some b) ∧
    (∀ x t b, target x t = some b → ∃ u, source x u = some b)

def tapeClock (M : TM) : Clock := fun x t =>
  (M.exec x (fun _ => false) t (initial M)).map Result.yes

def ramClock (M : Machine) : Clock := fun x t =>
  (M.exec x t).map Prod.fst

structure LocalRule where
  factor : Nat
  positive : 0 < factor
  update : Bits → Bits
  effective : FP update

structure Store where
  control : Bits
  cells : Nat → Bits

def LocalRule.tick (R : LocalRule) (x : Bits) (s : Store) : Bool ⊕ Store :=
  let w := R.factor * RAM.clog (x.length + 2)
  let i := unsigned (s.control.take w)
  let signal := (x[i]?).toList
  match R.update (tuple [bin x.length, s.control, s.cells i, signal]) with
  | [] => .inl false
  | [b] => .inl b
  | _ :: _ :: rest =>
    .inr ⟨rest.take (2*w),
      fun j => if j = i then (rest.drop (2*w)).take w else s.cells j⟩

def LocalRule.run (R : LocalRule) (x : Bits) : Nat → Store → Option Bool
  | 0, _ => none
  | t+1, s =>
    match R.tick x s with
    | .inl b => some b
    | .inr s' => R.run x t s'

def localClock (R : LocalRule) : Clock := fun x t =>
  R.run x t ⟨[], fun _ => []⟩

inductive Reference : Clock → Prop where
  | tape (M : TM) : Deterministic M → Reference (tapeClock M)
  | ram (M : Machine) : Reference (ramClock M)
  | bounded (R : LocalRule) : Reference (localClock R)

def singleton (F : Clock) : Model := ⟨Unit, fun _ => F⟩

def Admissible (A : Model) : Prop :=
  ∀ p : A.Code, Stable (A.run p) ∧
    ∃ R : Clock, Reference R ∧ Simulates (A.run p) R

def DTIME (T : Nat → Nat) : Set Lang :=
  {L | ∃ A : Model, Admissible A ∧ ∃ (p : A.Code) (C : Nat), 0 < C ∧
    ∀ x : Bits, ∃ b : Bool,
      A.run p x (C * (T x.length + 1)) = some b ∧ (b = true ↔ L x)}

end LinearSAT.Models


