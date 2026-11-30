-- Prove2me | Definitions.hex_87.hex_19.Def_B66P0603
-- name    : B66P0603
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:19:01.512138+00:00
-- url     : https://prove2.me/theorems/8719705a-eb46-5a3c-a0de-6b695c9ec673
-- title:
--   Labeled quotient pairs for an adjacent swap
-- statement:
--   The table indexes low exponents 0 and 1 separately from the remaining exponents 2 through n+1. The quotient takes tail sums, and the remainder collects all positive powers into the linear coefficient. Both orders return the X quotient first and Y quotient second.
-- source:
--   Formalized research result, inventory entry P06-03.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace BooleanAdjacentSwap

/-- Exponents 0,1 and 2,…,n+1 of a polynomial in one variable. -/
abbrev Exp (n : Nat) := Bool ⊕ Fin n
def exponent {n : Nat} : Exp n → Nat
  | .inl false => 0 | .inl true => 1 | .inr h => h.val+2

/-- Coefficient of degree k in the quotient by X²−X: a monomial X^(h+2)
contributes one copy in each position from 0 through h. -/
def quotient {R : Type} [AddCommMonoid R] {n : Nat} (c : Exp n → R) (k : Nat) : R :=
  ∑ h : Fin n, if k ≤ h.val then c (.inr h) else 0

/-- Remainder modulo X²−X. Positive exponents all reduce to X. -/
def reduce {R : Type} [AddCommMonoid R] {n : Nat} (c : Exp n → R) : Exp n → R
  | .inl false => c (.inl false)
  | .inl true => c (.inl true) + ∑ h : Fin n, c (.inr h)
  | .inr _ => 0

/-- Quotients are identified by variable, not by their position in the reduction order. -/
def firstX {R : Type} [AddCommMonoid R] {n m : Nat} (F : Exp n → Exp m → R) :
    (Nat → Exp m → R) × (Exp n → Nat → R) :=
  (fun k y => quotient (fun x => F x y) k,
   fun x k => quotient (fun y => reduce (fun u => F u y) x) k)

def firstY {R : Type} [AddCommMonoid R] {n m : Nat} (F : Exp n → Exp m → R) :
    (Nat → Exp m → R) × (Exp n → Nat → R) :=
  (fun k y => quotient (fun x => reduce (F x) y) k,
   fun x k => quotient (F x) k)

end BooleanAdjacentSwap


