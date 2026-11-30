-- Prove2me | Definitions.hex_a9.hex_39.Def_B66P0614
-- name    : B66P0614
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:23:19.824344+00:00
-- url     : https://prove2.me/theorems/a9395187-4083-5d42-aa1f-7b026a2ecdb0
-- title:
--   Source-degree filtrations for disjoint IPS polynomial constraints
-- statement:
--   Words represent commutative source monomials; their order is immaterial after multiplication. The marked-word span expresses arbitrary field coefficients and exactly the zero-placeholder restriction. Splitting words uses disjoint ordinary variables as well as disjoint placeholder sets.
-- source:
--   Formalized research result, inventory entry P06-14.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace DisjointIPS
open scoped TensorProduct

/-- A sparse source monomial is a word of ordinary variables and placeholders.
Repeated placeholders allow arbitrary nonlinear dependence. Length is degree BEFORE substitution. -/
abbrev Word (X I : Type) := List (X ⊕ I)

def marked {X I : Type} (w : Word X I) := ∃ i : I, Sum.inr i ∈ w

noncomputable def substWord {F X I : Type} [Field F] (A : I → MvPolynomial X F) (w : Word X I) : MvPolynomial X F :=
  (w.map (Sum.elim MvPolynomial.X A)).prod

/-- Vanishing with placeholders zero means all nonzero monomials contain a placeholder.
The span takes arbitrary finite field-linear combinations after substituting the axioms. -/
def generators {F X I : Type} [Field F] (A : I → MvPolynomial X F) (d : Nat) : Set (MvPolynomial X F) :=
  {v | ∃ w : Word X I, w.length ≤ d ∧ marked w ∧ substWord A w = v}

def localCert {F X I : Type} [Field F] (A : I → MvPolynomial X F) (d : Nat) : Prop :=
  1 ∈ Submodule.span F (generators A d)

/-- In the disjoint product, each monomial splits into an A and B monomial. The polynomial
ring in disjoint variables is represented by the tensor of their polynomial spaces. -/
def pairs {F X I Y J : Type} [Field F] (A : I → MvPolynomial X F) (B : J → MvPolynomial Y F) (d : Nat) :
    Set (MvPolynomial X F ⊗[F] MvPolynomial Y F) :=
  {v | ∃ (u : Word X I) (w : Word Y J), u.length+w.length ≤ d ∧ (marked u ∨ marked w) ∧ substWord A u ⊗ₜ[F] substWord B w = v}

def jointCert {F X I Y J : Type} [Field F] (A : I → MvPolynomial X F) (B : J → MvPolynomial Y F) (d : Nat) : Prop :=
  (1 : MvPolynomial X F) ⊗ₜ[F] (1 : MvPolynomial Y F) ∈ Submodule.span F (pairs A B d)

end DisjointIPS


