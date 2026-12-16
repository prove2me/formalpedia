-- Prove2me | Definitions.hex_f6.hex_bd.Def_P07AResult
-- name    : P07AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:06:30.542599+00:00
-- url     : https://prove2.me/theorems/f6bdf502-e568-53bb-852d-f54939adaf72
-- title:
--   Exact filtered annihilator counts for every binary quadratic by a two-variable recurrence — model
-- statement:
--   Strict finite-difference degree, annihilator and polar-radical subtypes, signed sum and an all-degree table.
-- source:
--   P07, 20261206T051030Z.

module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
set_option Elab.async false
open Finset Module

namespace QFilter
abbrev K := ZMod 2
variable {X : Type} [AddCommGroup X]
open Classical
noncomputable section

def diff (f : X → K) (u x : X) := f (x+u) + f x

/-- Strict degree filtration by finite differences. Below 0 contains only zero. -/
def Below : ℕ → (X → K) → Prop
  | 0, f => ∀ x, f x = 0
  | d+1, f => ∀ u, Below d (diff f u)

abbrev Anns (q : X → K) (d : ℕ) := { f : X → K // Below d f ∧ ∀ x, q x * f x = 0 }

abbrev Rad (q : X → K) := {u : X // ∀ x y, diff q u x = diff q u y}

def bias [Fintype X] (q : X → K) : ℤ := ∑ x, if q x = 0 then 1 else -1

/-- Null bias is represented by none; some a is a constant remainder. -/
def signCode : Option K → ℤ
  | none => 0
  | some a => if a = 0 then 1 else -1

/-- Number of square-free monomials on n letters of degree strictly below d. -/
def vol : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 0 else 1
  | n+1, d => vol n d + vol n (d-1)

/-- Annihilator dimension table: r hyperbolic pairs, t remaining variables. -/
def value (t : ℕ) (tag : Option K) : ℕ → ℕ → ℕ
  | 0, d => match tag with
    | none => vol (t-1) (d-1)
    | some c => if c = 0 then vol t d else 0
  | r+1, d => 2 * value t tag r (d-1) + vol (2*r+t) (d-2)

def Classification : Prop := ∀ (X : Type) [AddCommGroup X] [Module K X] [Fintype X]
    (n : ℕ), Fintype.card X = 2^n → ∀ q : X → K, Below 3 q →
    ∃ r t : ℕ, ∃ c : Option K, n = 2*r+t ∧ (c=none → 0<t) ∧
    Fintype.card (Rad q) = 2^t ∧ bias q = signCode c * 2^(r+t) ∧
    ∀ d, Fintype.card (Anns q d) = 2^(value t c r d)

end
end QFilter


