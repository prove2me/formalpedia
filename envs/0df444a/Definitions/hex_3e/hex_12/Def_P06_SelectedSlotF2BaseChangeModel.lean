-- Prove2me | Definitions.hex_3e.hex_12.Def_P06_SelectedSlotF2BaseChangeModel
-- name    : P06_SelectedSlotF2BaseChangeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:27:30.177896+00:00
-- url     : https://prove2.me/theorems/3e129bd0-1bca-5df7-a76c-a15f2c20b8cc
-- title:
--   Boolean selected-slot residuals over F₂
-- statement:
--   The Boolean-slot relation ideal and specialization of selected polynomial variables to zero or one, used to state a base-change counter-witness theorem. It does not claim coNP membership or provide an algorithm for constructing finite fields.
-- source:
--   P06 selected-slot repair research; injective coefficient base change and finite-field evaluation witness.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span

/-- Boolean relations on the selected finite polynomial variables. -/
noncomputable def finiteBooleanRelationIdeal {R : Type*} [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range fun i : Fin n =>
    MvPolynomial.X i ^ 2 - MvPolynomial.X i)

/-- View a Boolean value as zero or one in the coefficient ring. -/
def evalBooleanAux {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

/-- Specialize the first `n` polynomial variables at a Boolean assignment. -/
@[irreducible] noncomputable def evalBooleanProof {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → Bool) (p : MvPolynomial (Fin n) R) : R :=
  MvPolynomial.eval (fun i => evalBooleanAux (a i)) p


