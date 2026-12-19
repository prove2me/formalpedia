-- Prove2me | Definitions.hex_f7.hex_54.Def_P06_SeparatorEnvelopeModel
-- name    : P06_SeparatorEnvelopeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:07:17.238939+00:00
-- url     : https://prove2.me/theorems/f754e81b-037b-5673-8182-690d26a0121b
-- title:
--   Ordinary IPS degree under Boolean restriction of a variable block
-- statement:
--   A CNF on k separator variables and n other variables has m indexed clauses. Each variable occurs at most once in each clause: its entry is absent or specifies the bit required for violation. An empty clause has violation polynomial 1. Native generators are clause violation products and X²−X for each variable over F₂. A branch fixes the separator bits, leaving a polynomial ring on the remaining variables; deleted generators are zero slots. Certificates are ordinary polynomials in raw variables and independent source slots, zero at zero slots and one after generator substitution. Degree is the semantic total degree in all inputs before substitution. Source-linear certificates are sums of raw polynomials times individual slots. The minimum is infinite if no certificate exists.
-- source:
--   Formalization of candidate P06:v3:20261218T050545Z:01 (2026-12-18), with a distinct-variable-per-clause hypothesis and a direct ordinary-polynomial lifting proof.

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.WithBot

noncomputable section
namespace SeparatorIPS
open MvPolynomial

abbrev K := ZMod 2
abbrev P (V : Type) := MvPolynomial V K
variable {V T : Type}

def plug (f : T → P V) : P (V ⊕ T) →ₐ[K] P V := aeval (Sum.elim X f)

def line [Fintype T] (c : T → P V) : P (V ⊕ T) :=
  ∑ j, rename Sum.inl (c j) * X (Sum.inr j)

def linear [Fintype T] (f : T → P V) (d : ℕ) : Prop :=
  ∃ c : T → P V, (line c).totalDegree ≤ d ∧ plug 0 (line c) = 0 ∧ plug f (line c) = 1

def unrestricted (f : T → P V) (d : ℕ) : Prop :=
  ∃ p : P (V ⊕ T), p.totalDegree ≤ d ∧ plug 0 p = 0 ∧ plug f p = 1

def minimum (B : ℕ → Prop) : WithTop ℕ := ⨅ d, ⨅ (_ : B d), (d : WithTop ℕ)

def bit (x : P V) (b : Bool) := if b then x else 1 - x

def factor (x : P V) : Option Bool → P V
  | none => 1
  | some b => bit x b

/-- Each variable occurs at most once per clause. `some b` means violation requires b. -/
structure Formula (k n m : ℕ) where
  cut : Fin m → Fin k → Option Bool
  rest : Fin m → Fin n → Option Bool

abbrev Raw (k n : ℕ) := Fin k ⊕ Fin n
abbrev Slot (k n m : ℕ) := Fin m ⊕ Fin k ⊕ Fin n
abbrev Branch (k : ℕ) := Fin k → Bool
variable {k n m : ℕ}

namespace Formula
variable (F : Formula k n m)

def tail (j : Fin m) : P (Fin n) := ∏ i, factor (X i) (F.rest j i)

def full : Slot k n m → P (Raw k n)
  | .inl j => (∏ i, factor (X (.inl i)) (F.cut j i)) * rename Sum.inr (F.tail j)
  | .inr (.inl i) => X (.inl i) ^ 2 - X (.inl i)
  | .inr (.inr i) => X (.inr i) ^ 2 - X (.inr i)

/-- Deleted clauses and fixed-variable axioms are zero slots, preserving occurrence indices. -/
def residual (a : Branch k) : Slot k n m → P (Fin n)
  | .inl j => (∏ i, factor (if a i then 1 else 0) (F.cut j i)) * F.tail j
  | .inr (.inl _) => 0
  | .inr (.inr i) => X i ^ 2 - X i

def worst (B : (Slot k n m → P (Fin n)) → ℕ → Prop) : WithTop ℕ :=
  ⨆ a, minimum (B (F.residual a))

end Formula

/-- The four violations 1-u, u(1-s), s(1-v), v, with separator s. -/
def sharp : Formula 1 2 4 where
  cut j _ := if j = 1 then some false else if j = 2 then some true else none
  rest j i := if i = 0 then
      if j = 0 then some false else if j = 1 then some true else none
    else if j = 2 then some false else if j = 3 then some true else none

def Statement : Prop :=
  (∀ {k n m : ℕ} (F : Formula k n m),
    F.worst unrestricted ≤ minimum (unrestricted F.full) ∧
    F.worst linear ≤ minimum (linear F.full) ∧
    minimum (linear F.full) ≤ F.worst linear + k) ∧
  (∀ a, minimum (linear (sharp.residual a)) = 1) ∧
  minimum (linear sharp.full) = 2

end SeparatorIPS


