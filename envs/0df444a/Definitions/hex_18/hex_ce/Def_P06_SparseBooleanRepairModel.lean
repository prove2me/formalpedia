-- Prove2me | Definitions.hex_18.hex_ce.Def_P06_SparseBooleanRepairModel
-- name    : P06_SparseBooleanRepairModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:53:45.558693+00:00
-- url     : https://prove2.me/theorems/18ce0092-6d44-565a-aff3-5d1ea6313a51
-- title:
--   Sparse native clause substitutions and Boolean-slot repairs over F₂
-- statement:
--   Defines native clause sources as products of literal factors, explicit lists of source monomials, ordinary polynomial substitution in disjoint x, Y and Z variables, homogeneous Boolean-slot linear repairs, and a shared-wire binary arithmetic gate budget.
-- source:
--   P06:v3:20261218T060545Z:01, Linear-factor-cost ordinary repair for sparse Boolean identities in native CNF source slots. The formal construction uses a recurrence for repeated factors.

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

noncomputable section
namespace SparseRepair
open MvPolynomial

abbrev K := ZMod 2
abbrev Lit (n : Nat) := Fin n × Bool
abbrev Poly (n : Nat) := MvPolynomial (Fin n) K
abbrev Slot (n m : Nat) := Fin n ⊕ Fin m ⊕ Fin n
abbrev Cert (n m : Nat) := MvPolynomial (Slot n m) K
abbrev Native (n m : Nat) := Fin m → List (Lit n)
abbrev Term (m : Nat) := List (Fin m)

variable {n m : Nat}

def factor {A : Type} [CommSemiring A] (v : Fin n → A) (l : Lit n) : A :=
  if l.2 then 1 + v l.1 else v l.1

def product {A : Type} [CommSemiring A] (v : Fin n → A) (ls : List (Lit n)) :=
  (ls.map (factor v)).prod

def xx (i : Fin n) : Cert n m := X (.inl i)
def yy (j : Fin m) : Cert n m := X (.inr (.inl j))
def zz (i : Fin n) : Cert n m := X (.inr (.inr i))
def bit (i : Fin n) : Poly n := X i * X i + X i

def substitute (y : Fin m → Poly n) (z : Fin n → Poly n) : Cert n m →ₐ[K] Poly n :=
  aeval (Sum.elim X (Sum.elim y z))

def native (F : Native n m) (j : Fin m) : Poly n := product X (F j)
def spec (F : Native n m) := substitute (native F) bit

def monomialY (t : Term m) : Cert n m := (t.map yy).prod
def original (ts : List (Term m)) : Cert n m := (ts.map monomialY).sum

def weight (F : Native n m) (ts : List (Term m)) :=
  (ts.map (fun t => t.length + 5 * (t.flatMap F).length + 2)).sum

/-- Homogeneous linear in the Boolean slots, with coefficients built from literals only. -/
inductive Linear : Cert n m → Prop where
  | zero : Linear 0
  | slot (i : Fin n) : Linear (zz i)
  | times (l : Lit n) {p} : Linear p → Linear (factor xx l * p)
  | plus {p q} : Linear p → Linear q → Linear (p + q)

/-- A set of simultaneously available wires, indexed by an upper bound on binary gates.
    Gate extension retains old wires; independent programs may be concatenated. -/
inductive Built : Nat → Set (Cert n m) → Prop where
  | inputs : Built 0 {p | p = 0 ∨ p = 1 ∨ ∃ i, p = X i}
  | add {k s p q} : Built k s → p ∈ s → q ∈ s → Built (k+1) (insert (p+q) s)
  | mul {k s p q} : Built k s → p ∈ s → q ∈ s → Built (k+1) (insert (p*q) s)
  | join {k l s t} : Built k s → Built l t → Built (k+l) (s ∪ t)
  | weaken {k l s} : Built k s → k ≤ l → Built l s

def Statement (F : Native n m) (ts : List (Term m)) (d D : Nat) : Prop :=
  ∃ r : Cert n m, Linear r ∧ r.totalDegree ≤ D - 1 ∧
    substitute 0 0 r = 0 ∧ substitute 0 0 (original ts + r) = 0 ∧
    spec F (original ts + r) = 1 ∧
    (original ts + r).totalDegree ≤ max d (D - 1) ∧
    ∃ s, Built (weight F ts) s ∧ original ts + r ∈ s

end SparseRepair


