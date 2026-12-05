-- Prove2me | Definitions.hex_fa.hex_87.Def_nf185_pa_arith
-- name    : nf185_pa_arith
-- status  : Definition
-- author  : @LG
-- created : 2026-11-21T17:38:01.683535+00:00
-- url     : https://prove2.me/theorems/fa87f2ee-357d-41f8-8caa-f82731b39ecc
-- title:
--   NF185 PA: first-order arithmetic syntax and standard semantics
-- statement:
--   De Bruijn-indexed syntax for the ordered-ring language $\{0,1,+,\times,<,=\}$: terms and formulas, the free-index bound, closed sentences, and Tarski evaluation in the standard natural numbers. `stdTrue` is truth in $\mathbb{N}$ under the empty assignment.
-- source:
--   https://github.com/wlad-svennik/notes/blob/bfc960b0725ecab9be07518cc35954662f2592e7/nf-bb185/pa/NF185_PA_verification.tar.xz (Foundation/FirstOrder/Arithmetic)

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-! Standalone first-order arithmetic for the NF185 PA mission.
De Bruijn-indexed syntax for the ordered-ring language {0,1,+,*,<,=}, standard
semantics, a Hilbert proof system for first-order logic with equality, the fixed
PA presentation (ordered-semiring base axioms + full induction), derivability and
syntactic consistency. Faithful in content to FFL.FirstOrder.Arithmetic (Peano)
in the source development. -/
namespace NF185PA

inductive Term where
  | zero | one
  | var (i : Nat)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Formula where
  | bot
  | eq (a b : Term)
  | lt (a b : Term)
  | and (a b : Formula)
  | or (a b : Formula)
  | imp (a b : Formula)
  | all (a : Formula)
  | ex (a : Formula)
  deriving DecidableEq, Repr

def Formula.neg (a : Formula) : Formula := .imp a .bot
def Formula.top : Formula := .imp .bot .bot
def Formula.le (a b : Term) : Formula := .or (.lt a b) (.eq a b)

-- free variable bound: all free indices are < n
def Term.bound : Term → Nat → Prop
  | .zero, _ | .one, _ => True
  | .var i, n => i < n
  | .add a b, n | .mul a b, n => a.bound n ∧ b.bound n

def Formula.bound : Formula → Nat → Prop
  | .bot, _ => True
  | .eq a b, n | .lt a b, n => a.bound n ∧ b.bound n
  | .and a b, n | .or a b, n | .imp a b, n => a.bound n ∧ b.bound n
  | .all a, n | .ex a, n => a.bound (n + 1)

def Formula.Closed (a : Formula) : Prop := a.bound 0

-- standard evaluation
def Term.natVal : Term → (Nat → Nat) → Nat
  | .zero, _ => 0
  | .one, _ => 1
  | .var i, s => s i
  | .add a b, s => a.natVal s + b.natVal s
  | .mul a b, s => a.natVal s * b.natVal s

def Formula.natEval : Formula → (Nat → Nat) → Prop
  | .bot, _ => False
  | .eq a b, s => a.natVal s = b.natVal s
  | .lt a b, s => a.natVal s < b.natVal s
  | .and a b, s => a.natEval s ∧ b.natEval s
  | .or a b, s => a.natEval s ∨ b.natEval s
  | .imp a b, s => a.natEval s → b.natEval s
  | .all a, s => ∀ x : Nat, a.natEval (fun i => match i with | 0 => x | j+1 => s j)
  | .ex a, s => ∃ x : Nat, a.natEval (fun i => match i with | 0 => x | j+1 => s j)

def Formula.stdTrue (a : Formula) : Prop := a.natEval (fun _ => 0)

end NF185PA


