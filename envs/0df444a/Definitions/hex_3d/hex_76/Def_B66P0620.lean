-- Prove2me | Definitions.hex_3d.hex_76.Def_B66P0620
-- name    : B66P0620
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:25:14.885925+00:00
-- url     : https://prove2.me/theorems/3d76002d-a3a9-5665-aa9b-2030f42e9ce6
-- title:
--   Cancellation-blind product envelope for a Boolean IPS example
-- statement:
--   Size counts formula nodes, degree is the syntactic maximum or sum at each gate. Introduce one fresh variable per factor and prefix its exponent to the previous support when propagating without cancellation.
-- source:
--   Formalized research result, inventory entry P06-20.

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace BinaryCubeEnvelope

inductive Expr (α : Type) where
  | one | slot (x : α) | add (x y : Expr α) | mul (x y : Expr α)

def value {α R : Type} [Lean.Grind.CommRing R] (v : α → R) : Expr α → R
  | .one => 1 | .slot x => v x | .add x y => value v x + value v y | .mul x y => value v x * value v y

def nodes {α : Type} : Expr α → Nat
  | .one | .slot _ => 1 | .add x y | .mul x y => nodes x + nodes y + 1

def degree {α : Type} : Expr α → Nat
  | .one => 0 | .slot _ => 1 | .add x y => max (degree x) (degree y) | .mul x y => degree x + degree y

def product {α : Type} : List α → Expr (Option α)
  | [] => .one | a :: xs => .mul (.add .one (.slot (some a))) (product xs)

def certificate {α : Type} (xs : List α) : Expr (Option α) := .add (.add (.slot none) (product xs)) .one

def positiveAxiom {α R : Type} [Lean.Grind.CommRing R] (xs : List α) (x : α → R) := value (fun i => i.elim 0 x) (product xs)

/-- When a new variable occurs only in the new factor (1+x), Minkowski addition
with its two exponents prefixes 0 or 1, leaving every old exponent unchanged. -/
def productEnvelope : (n : Nat) → Set (Fin n → Nat)
  | 0 => Set.univ
  | n+1 => {e | (e 0 = 0 ∨ e 0 = 1) ∧ (fun i => e i.succ) ∈ productEnvelope n}

/-- Gate-wise support of C(F)-1: two identical products and two constant leaves;
addition takes union even if entire subexpressions cancel. -/
def gateEnvelope (n : Nat) : Set (Fin n → Nat) := (productEnvelope n ∪ productEnvelope n) ∪ {(fun _ => 0)} ∪ {(fun _ => 0)}

def listVars (n : Nat) := List.ofFn (fun i : Fin n => i)

end BinaryCubeEnvelope


