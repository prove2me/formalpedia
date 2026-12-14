-- Prove2me | Definitions.hex_35.hex_7c.Def_AtlasBitStacks
-- name    : AtlasBitStacks
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:18:24.603028+00:00
-- url     : https://prove2.me/theorems/357c3159-962b-5ff9-9948-3f8aa3cebb85
-- title:
--   Finite-control bit stacks and polynomial clocks
-- statement:
--   A program has a fixed finite bank of stacks containing bits. The input starts on stack zero. Each instruction inspects the top of each stack, can keep, pop, or push one bit per stack, and can emit one bit. StackFP requires a finite control and a single polynomial clock on all inputs.
-- source:
--   Atlas500/GroupB/Models.lean and Circuits.lean, edition 59bcdc22affdca1f5b84162a707ff9948f276023, https://github.com/vaclavrozhon/atlas/tree/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB. Specialization to the published TCS7167PackedSubsetSum.candidate_fp. The compiler, packet format, clock and arithmetic implementation here are original Lean constructions.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

namespace AtlasBitStacks
open Atlas500.B

inductive Edit where
  | keep
  | pop
  | push (b : Bool)
  deriving DecidableEq

def Edit.apply : Edit → Word → Word
  | .keep, w => w
  | .pop, w => w.tail
  | .push b, w => b :: w

abbrev Bank (t : ℕ) := Fin (t+1) → Word
abbrev Instruction (Q : Type) (t : ℕ) := Q × (Fin (t+1) → Edit) × Option Bool

/-- A fixed finite control can inspect all stack tops, emit at most one
bit, and simultaneously replace each stack by itself, its tail, or a cons. -/
structure Program (Q : Type) (t : ℕ) where
  start : Q
  table : Q → (Fin (t+1) → Option Bool) → Option (Instruction Q t)

def run {Q : Type} {t : ℕ} (P : Program Q t) :
    ℕ → Q → Bank t → Word → Option Word
  | 0, _, _, _ => none
  | fuel+1, q, bank, rev =>
    match P.table q (fun i => (bank i)[0]?) with
    | none => some rev.reverse
    | some (next,cmd,out) => run P fuel next (fun i => (cmd i).apply (bank i)) (out.toList ++ rev)

def input (t : ℕ) (w : Word) : Bank t := fun i => if i = 0 then w else []

/-- Polynomial-clock bit-stack realization. The bank size and the finite
control are fixed independently of the input. -/
def StackFP (f : Word → Word) : Prop :=
  ∃ (n t B k : ℕ) (P : Program (Fin (n+1)) t),
    ∀ w, run P (polyBound B k w.length) P.start (input t w) [] = some (f w)

end AtlasBitStacks


