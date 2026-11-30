-- Prove2me | Definitions.hex_d6.hex_ef.Def_Def_AffineSelectorPropagation
-- name    : Def_AffineSelectorPropagation
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:27:34.325004+00:00
-- url     : https://prove2.me/theorems/d6efbd02-fee3-5de1-9851-0728619a944e
-- title:
--   Affine row closure and selector polynomial identities over F₂
-- statement:
--   Represents affine rows as F₂ coefficient vectors, legal duplicate-free propagation orders and saturated spans, the selected affine polynomials in the combined x/t ring, and multilinear selector outputs with degree zero in their own selection bit. The target asserts equivalence both for existence of a contradictory legal order and for all saturated legal orders.
-- source:
--   Research candidate P06:continuation:20261128T145030Z:selector-self-dependence, Theorem A; fixed source commit ebb73b45440d942cd7b502b0edee1edd3120eb4b; research-archive/math-seats/live/2026-11-28/P06-continuation-20261129-selector-self-dependence.md.

import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace AffineSelectorPropagation

abbrev F2 := ZMod 2
abbrev AffineRow (n : ℕ) := Fin (n + 1) → F2
abbrev Selector (m : ℕ) := MvPolynomial (Fin m) F2
abbrev Combined (n m : ℕ) := MvPolynomial (Fin n ⊕ Fin m) F2

structure Instance (n m : ℕ) where
  row0 : Fin m → AffineRow n
  row1 : Fin m → AffineRow n

def difference {n m : ℕ} (I : Instance n m) (j : Fin m) : AffineRow n :=
  I.row0 j + I.row1 j

def constantOne (n : ℕ) : AffineRow n :=
  fun i => if i = Fin.last n then 1 else 0

def rowSpan {n m : ℕ} (I : Instance n m) (order : List (Fin m)) : Submodule F2 (AffineRow n) :=
  Submodule.span F2 {r | ∃ j ∈ order, r = I.row0 j}

def admissibleOrder {n m : ℕ} (I : Instance n m) (order : List (Fin m)) : Prop :=
  order.Nodup ∧ ∀ pos j, order[pos]? = some j → difference I j ∈ rowSpan I (order.take pos)

def closedOrder {n m : ℕ} (I : Instance n m) (order : List (Fin m)) : Prop :=
  ∀ j, j ∉ order → difference I j ∉ rowSpan I order

def propagationContradiction {n m : ℕ} (I : Instance n m) : Prop :=
  ∃ order, admissibleOrder I order ∧ constantOne n ∈ rowSpan I order

def affinePolynomial {n m : ℕ} (a : AffineRow n) : Combined n m :=
  MvPolynomial.C (a (Fin.last n)) +
    ∑ i : Fin n, MvPolynomial.C (a i.castSucc) * MvPolynomial.X (Sum.inl i)

def selectedRow {n m : ℕ} (I : Instance n m) (j : Fin m) : Combined n m :=
  affinePolynomial (I.row0 j) + MvPolynomial.X (Sum.inr j) *
    (affinePolynomial (I.row0 j) + affinePolynomial (I.row1 j))

def selectorCertificate {n m : ℕ} (I : Instance n m) (lam : Fin m → Selector m) : Combined n m :=
  ∑ j : Fin m, MvPolynomial.rename Sum.inr (lam j) * selectedRow I j

def selectorFeasible {n m : ℕ} (I : Instance n m) : Prop :=
  ∃ lam : Fin m → Selector m,
    (∀ j i, MvPolynomial.degreeOf i (lam j) ≤ 1) ∧
    (∀ j, MvPolynomial.degreeOf j (lam j) = 0) ∧
    selectorCertificate I lam = 1

def FullStatement : Prop :=
  ∀ (n m : ℕ) (I : Instance n m),
    (propagationContradiction I ↔ selectorFeasible I) ∧
    (selectorFeasible I ↔
      ∀ order, admissibleOrder I order → closedOrder I order →
        constantOne n ∈ rowSpan I order)

end AffineSelectorPropagation


