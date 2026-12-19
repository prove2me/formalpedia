-- Prove2me | Definitions.hex_4e.hex_75.Def_P06_WeightedSourceLinearizationModel
-- name    : P06_WeightedSourceLinearizationModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:08:57.713643+00:00
-- url     : https://prove2.me/theorems/4e759db9-97ec-5a39-805d-0390ab7b1631
-- title:
--   Weighted layers and shared arithmetic wires for ordinary source certificates over F₂
-- statement:
--   Defines ordinary polynomials in disjoint raw and source variables, substitution, raw coefficients, homogeneous source linearity, a shared-wire binary gate model, positive-degree activation, weighted polynomial coefficients and the transport guarantee.
-- source:
--   P06:v3:20261218T081545Z:01, Source-linear transport selecting the highest native-degree slot in each weight stratum. Formalized using exact polynomial scaling and a shared-wire induction.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

noncomputable section
namespace WeightedIPS
open MvPolynomial

abbrev K := ZMod 2
abbrev Var (n m : Nat) := Fin n ⊕ Fin m
abbrev R (n m : Nat) := MvPolynomial (Var n m) K
abbrev Bank (n m : Nat) := Fin m → R n m
variable {n m : Nat}

def sub (F : Bank n m) : R n m →ₐ[K] R n m := aeval (Sum.elim (fun i => X (.inl i)) F)
def Raw (p : R n m) : Prop := ∀ z : Bank n m, sub z p = p

/-- Homogeneous linear combinations of fresh slots with ordinary polynomial coefficients. -/
inductive Linear : R n m → Prop where
  | zero : Linear 0
  | source (j : Fin m) : Linear (X (.inr j))
  | plus {p q} : Linear p → Linear q → Linear (p+q)
  | times {p q} : Raw p → Linear q → Linear (p*q)

/-- Available polynomial wires of a straight-line computation. Earlier wires are retained. -/
inductive Built : Nat → Set (R n m) → Prop where
  | inputs : Built 0 {p | p = 0 ∨ p = 1 ∨ ∃ i, p = X i}
  | add {b s p q} : Built b s → p ∈ s → q ∈ s → Built (b+1) (insert (p+q) s)
  | mul {b s p q} : Built b s → p ∈ s → q ∈ s → Built (b+1) (insert (p*q) s)
  | pad {b c s} : Built b s → b ≤ c → Built c s

def active (F : Bank n m) (k : Nat) : Bank n m := fun j =>
  if 0 < (F j).totalDegree ∧ (F j).totalDegree ≤ k then F j else 0

def wt (F : Bank n m) : Var n m → Nat := Sum.elim (fun _ => 1) (fun j => (F j).totalDegree)

def value (F : Bank n m) (k : Nat) : Var n m → R n m :=
  Sum.elim (fun i => X (.inl i)) (active F k)

def scale (F : Bank n m) (k : Nat) : R n m →ₐ[K] Polynomial (R n m) :=
  aeval (fun i => Polynomial.monomial (wt F i) (value F k i))

def layer (F : Bank n m) (p : R n m) (k h : Nat) := (scale F k p).coeff h

def overhead (s W : Nat) := s * (8 * (W+1) * (W+1)) + (W+1) + 1

def Result (F : Bank n m) (s b w W E : Nat) : Prop :=
  ∃ p : R n m, Linear p ∧ sub 0 p = 0 ∧ sub F p = 1 ∧ p.totalDegree ≤ E ∧
    ∃ t, Built (b + w * overhead s W) t ∧ p ∈ t

def Statement (F : Bank n m) (C : R n m) (s b w D : Nat) : Prop :=
  let W := max 1 w * D
  Result F s b w W (max 1 W) ∧
  (∀ E : Nat, (∀ k < w, ∀ h ≤ W, layer F C (k+1) h ≠ layer F C k h → h ≤ k + E) →
    Result F s b w W (max 1 E))

end WeightedIPS


