-- Prove2me | Definitions.hex_c3.hex_49.Def_LinearSAT_Core
-- name    : LinearSAT_Core
-- status  : Definition
-- author  : @kaoru123XD
-- created : 2026-12-19T00:58:55.515144+00:00
-- url     : https://prove2.me/theorems/c349f3f7-8513-56f2-b70c-ec3b90ab3e96
-- title:
--   Unrestricted formula SAT and deterministic word-RAM time
-- statement:
--   For a natural number $i$, let $u_i$ be its shortest binary representation, most significant bit first, with $u_0=0$. Put $D(i)=1^{|u_i|}0u_i$. Formulas are finite trees with variables $X_i$, constants $b\in\{0,1\}$, negation, conjunction and disjunction. Encode these in the same order by $D(0)D(i)$, $D(1)b$, $D(2)E(f)$, $D(3)E(f)E(g)$ and $D(4)E(f)E(g)$. The language is
--
--   $$
--   \mathrm{SAT}=\{E(f)\mid \exists v:\mathbb N\to\{0,1\},\ f(v)=1\}.
--   $$
--
--   One fixed finite program uses unsigned words of width $w=B\lceil\log_2(|x|+2)\rceil$ for fixed $B\ge1$. It starts at instruction zero with $|x|$ in register zero, all remaining registers and work cells zero, and output empty. The read-only input is packed from the left, high bit first, with right zero padding and zero beyond its end.
--
--   Each literal, copy, bit operation, modular addition or subtraction, logical shift, one-word input read, memory load or store, jump, equality or unsigned order branch, word emission and Boolean halt costs one instruction. Results wrap modulo $2^w$, and shifts of at least $w$ yield zero. Register numbers and labels are fixed. An invalid counter loops. Random draws, wide operations, multiplication, division and remainder are forbidden.
--
--   For $T:\mathbb N\to\mathbb N$ define
--
--   $$
--   L\in\mathrm{DTIME}(T)\iff
--   \exists M,\ \exists C\ge1,\ \forall x,\ M(x)\ \text{halts correctly within } C(T(|x|)+1)\text{ steps}.
--   $$
--
--   Correctness means that the Boolean verdict is true exactly on $L$. The write-only output is unrestricted. This definition charges all computation starting from raw bits and gives the same program to all lengths.
-- source:
--   Mission conventions, §Mathematical setting. Václav Rozhoň, TCS500 Atlas, edition 59bcdc22, Group A, RAM.lean, AtlasA.RAM.BF, BF.enc, BF.val, restricted, step, packed and run. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean TCS500 Atlas, Group A, Computation.lean, AtlasA.pack, pair, codeNat, Class, P, NP, FP, Reduction and CompleteNP. https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

namespace LinearSAT
open AtlasA AtlasA.RAM

def Satisfiable (f : BF) : Prop :=
  ∃ v : Nat → Bool, f.val v = true

def SAT : Lang := fun x =>
  ∃ f : BF, f.enc = x ∧ Satisfiable f

structure Machine where
  prog : Program
  factor : Nat
  positive : 0 < factor
  legal : restricted false false false false false prog

def Machine.width (M : Machine) (x : Bits) : Nat :=
  M.factor * clog (x.length + 2)

def Machine.start (M : Machine) (x : Bits) : State (M.width x) :=
  init (M.width x) (packed (M.width x) x) [x.length]

def Machine.exec (M : Machine) (x : Bits) (fuel : Nat) : Option (Bool × List Nat) :=
  run M.prog fuel (fun _ => 0) (M.start x)

def Machine.CorrectWithin (M : Machine) (L : Lang) (x : Bits) (fuel : Nat) : Prop :=
  ∃ b out, M.exec x fuel = some (b, out) ∧ (b = true ↔ L x)

def DTIME (T : Nat → Nat) : Set Lang :=
  {L | ∃ (M : Machine) (C : Nat), 0 < C ∧
    ∀ x : Bits, M.CorrectWithin L x (C * (T x.length + 1))}

end LinearSAT


