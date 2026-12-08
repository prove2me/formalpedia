-- Prove2me | Definitions.hex_0c.hex_83.Def_TCS500_Atlas_BoundedWidthSAT
-- name    : TCS500_Atlas_BoundedWidthSAT
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:07.380085+00:00
-- url     : https://prove2.me/theorems/0c83906c-3159-55f9-9c95-6ad12c925107
-- title:
--   Time bounds for bounded-width SAT on deterministic multitape machines
-- statement:
--   A CNF formula on $n$ variables is a list of clauses, each a list of signed variable indices. Its code records the variable count, clause count, individual lengths and literal data. Valid width-$q$ formulas use every declared variable and have at most $q$ literals per clause. Clauses may repeat.
--
--   For real $r$, the time predicate asks for one finite deterministic multitape machine with a valid-input bound
--
--   $$T(F) \le C 2^{r n} (N+1)^d,$$
--
--   where $N$ is the encoded length. The machine decides satisfiability on valid inputs and rejects malformed strings in polynomial time. This common predicate fixes the model used for the exponential-time hypotheses at width three and across all fixed widths.
-- source:
--   TCS-6593 and TCS-6595, shared machine and binary encoding. https://vaclavrozhon.github.io/atlas/index.html#TCS-6593. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/SAT/BenchmarkSAT.lean (natCode through RawInTime). Syntax and truth: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/SAT/Upstream/ThreeSatStatement.lean, Sat3.Lit, CNF, Satisfiable; Apache 2.0.

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
The three declarations in namespace Sat3 are excerpts under Apache-2.0.
SPDX-License-Identifier: Apache-2.0
-/
namespace Sat3

/-- A literal on x₀ … xₙ₋₁: a variable, and the value of it that makes the literal true. -/
abbrev Lit (n : ℕ) : Type := Fin n × Bool

/-- A clause is the OR of a list of literals; a formula is the AND of a list of clauses. -/
abbrev CNF (n : ℕ) : Type := List (List (Lit n))

/-- Some assignment makes a literal of every clause true. -/
def Satisfiable {n : ℕ} (φ : CNF n) : Prop := ∃ a : Fin n → Bool, ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2

end Sat3

namespace TCS500.SAT
open Sat3 (CNF Lit Satisfiable)

def natCode (a : Nat) : List Bool :=
  let b := (a+1).log2 + 1
  List.replicate b true ++ [false] ++ ((List.range b).reverse.map (a+1).testBit)

def literalCode {n : Nat} (l : Lit n) : List Bool := (!l.2) :: natCode (l.1.val+1)
def clauseCode {n : Nat} (c : List (Lit n)) : List Bool := natCode c.length ++ c.flatMap literalCode

def encode {n : Nat} (f : CNF n) : List Bool :=
  natCode n ++ natCode f.length ++ f.flatMap clauseCode

def RawValid (q : Nat) {n : Nat} (f : CNF n) : Prop :=
  (∀ c ∈ f, c.length ≤ q) ∧ ∀ i : Fin n, ∃ c ∈ f, ∃ l ∈ c, l.1 = i

def WellFormed (q : Nat) (bits : List Bool) : Prop :=
  ∃ (n : Nat) (f : CNF n), RawValid q f ∧ encode f = bits

inductive Direction where
  | left | stay | right

inductive Instruction (state symbol tape : Type) where
  | halt (answer : Bool)
  | advance (next : state) (write : tape → symbol) (move : tape → Direction)

/-- Each finite table is one uniform program. Symbols 0, 1, 2 are blank,
input bit 0, input bit 1. Remaining symbols are for the work tapes. -/
structure Machine where
  extraStates : Nat
  extraSymbols : Nat
  extraTapes : Nat
  transition : Fin (extraStates+1) → (Fin (extraTapes+1) → Fin (extraSymbols+3)) →
    Instruction (Fin (extraStates+1)) (Fin (extraSymbols+3)) (Fin (extraTapes+1))

structure Config (M : Machine) where
  state : Fin (M.extraStates+1)
  head : Fin (M.extraTapes+1) → Int
  data : Fin (M.extraTapes+1) → Int → Fin (M.extraSymbols+3)

def start (M : Machine) (bits : List Bool) : Config M where
  state := 0
  head := fun _ => 0
  data := fun tape pos =>
    if tape = 0 ∧ pos ≥ 0 then
      match bits[pos.toNat]? with
      | none => 0
      | some false => 1
      | some true => 2
    else 0

def run (M : Machine) : Nat → Config M → Option Bool
  | 0, _ => none
  | t+1, c =>
    match M.transition c.state (fun i => c.data i (c.head i)) with
    | .halt b => some b
    | .advance next write move =>
      run M t {
        state := next
        head := fun i => match move i with
          | .left => c.head i - 1
          | .stay => c.head i
          | .right => c.head i + 1
        data := fun i p => if p = c.head i then write i else c.data i p }

noncomputable def RawInTime (q : Nat) (rate : ℝ) : Prop :=
  ∃ (M : Machine) (C d D e : Nat), 0 < C ∧ 0 < D ∧
    (∀ (n : Nat) (f : CNF n), RawValid q f →
      let bits := encode f
      ∃ b : Bool, (b = true ↔ Satisfiable f) ∧
        run M ⌊(C : ℝ) * (2 : ℝ) ^ (rate * n) * ((bits.length+1 : Nat) : ℝ) ^ d⌋₊
          (start M bits) = some b) ∧
    (∀ bits, ¬ WellFormed q bits → run M (D * (bits.length+1)^e) (start M bits) = some false)

end TCS500.SAT


