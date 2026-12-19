-- Prove2me | Definitions.hex_9a.hex_de.Def_P06_AffineSquareSlotRepairDefinition
-- name    : P06_AffineSquareSlotRepairDefinition
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:36:11.085+00:00
-- url     : https://prove2.me/theorems/9adeb9e8-6022-5e15-8377-0e8d2499efc8
-- title:
--   Linear square-slot replacement component
-- statement:
--   A finite-dimensional characteristic-two polynomial identity for replacing a squared linear factor by a slot-corrected linear factor, with exact Boolean substitution, zero-slot vanishing, and a total-degree bound.
-- source:
--   P06 affine-norm repair research artifacts; linear square-factor component only.

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false

noncomputable section

namespace P06AffineSquareRepair

abbrev BasePoly (R : Type) [CommRing R] (n : Nat) := MvPolynomial (Fin n) R
abbrev SlotPoly (R : Type) [CommRing R] (n : Nat) := MvPolynomial (Fin n ⊕ Fin n) R

def baseVar {R : Type} [CommRing R] {n : Nat} (i : Fin n) : SlotPoly R n :=
  MvPolynomial.X (Sum.inl i)

def slotVar {R : Type} [CommRing R] {n : Nat} (i : Fin n) : SlotPoly R n :=
  MvPolynomial.X (Sum.inr i)

def booleanSlotEval {R : Type} [CommRing R] {n : Nat}
    (p : SlotPoly R n) : BasePoly R n :=
  MvPolynomial.eval₂ (MvPolynomial.C : R →+* BasePoly R n)
    (fun s => match s with
      | Sum.inl i => MvPolynomial.X i
      | Sum.inr i => MvPolynomial.X i ^ 2 + MvPolynomial.X i) p

def zeroSlotEval {R : Type} [CommRing R] {n : Nat}
    (p : SlotPoly R n) : BasePoly R n :=
  MvPolynomial.eval₂ (MvPolynomial.C : R →+* BasePoly R n)
    (fun s => match s with
      | Sum.inl i => MvPolynomial.X i
      | Sum.inr _ => 0) p

def linearSquareSource {R : Type} [CommRing R] {n : Nat}
    (c : Fin n → R) : BasePoly R n :=
  (∑ i ∈ Finset.univ, MvPolynomial.C (c i) * MvPolynomial.X i) ^ 2

def originalSquareFactor {R : Type} [CommRing R] {n : Nat}
    (c : Fin n → R) : SlotPoly R n :=
  ∑ i ∈ Finset.univ, MvPolynomial.C (c i ^ 2) * baseVar i ^ 2

def squareFactorReplacement {R : Type} [CommRing R] {n : Nat}
    (c : Fin n → R) : SlotPoly R n :=
  ∑ i ∈ Finset.univ, MvPolynomial.C (c i ^ 2) * (baseVar i + slotVar i)

def externalSlotFactor {R : Type} [CommRing R] {n : Nat}
    (d : Fin n → R) : SlotPoly R n :=
  ∑ i ∈ Finset.univ, MvPolynomial.C (d i) * slotVar i

def repairedSquareTerm {R : Type} [CommRing R] {n : Nat}
    (outer : SlotPoly R n) (d c : Fin n → R) : SlotPoly R n :=
  externalSlotFactor d * outer * squareFactorReplacement c

def originalSquareTerm {R : Type} [CommRing R] {n : Nat}
    (outer : SlotPoly R n) (d c : Fin n → R) : SlotPoly R n :=
  externalSlotFactor d * outer * originalSquareFactor c

end P06AffineSquareRepair

/-- Replacement of a squared affine factor by its Boolean-slot form, together
with vanishing when all correction slots are zero and a total-degree bound. -/
structure P06_AffineSquareSlotRepairDefinition
    (R : Type) [CommRing R] [Nontrivial R] (n m : Nat)
    (hchar : ∀ a : R, a + a = 0) (outer : P06AffineSquareRepair.SlotPoly R n)
    (d c : Fin n → R) : Prop where
  substitution_preserves_term :
    P06AffineSquareRepair.booleanSlotEval
        (P06AffineSquareRepair.repairedSquareTerm outer d c) =
      P06AffineSquareRepair.booleanSlotEval
        (P06AffineSquareRepair.originalSquareTerm outer d c)
  zero_slots_vanish :
    P06AffineSquareRepair.zeroSlotEval
        (P06AffineSquareRepair.repairedSquareTerm outer d c) = 0
  degree_bound :
    outer.totalDegree + 2 ≤ m →
      (P06AffineSquareRepair.repairedSquareTerm outer d c).totalDegree ≤ m

end


