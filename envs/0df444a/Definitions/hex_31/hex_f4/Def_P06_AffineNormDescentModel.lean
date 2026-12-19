-- Prove2me | Definitions.hex_31.hex_f4.Def_P06_AffineNormDescentModel
-- name    : P06_AffineNormDescentModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T16:32:40.25399+00:00
-- url     : https://prove2.me/theorems/31f47573-2b41-5b70-bb4b-77ad8038bc68
-- title:
--   Binary affine norm polynomial
-- statement:
--   The product of successive Frobenius-conjugate affine rows of a basis of a finite extension of F₂.
-- source:
--   P06-02:20261218T073321Z:01 (field-of-coefficients descent for the affine norm)

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

noncomputable section

namespace P06AffineCoefficient

variable {R : Type} [CommRing R]

abbrev APoly (n : Nat) := MvPolynomial (Fin n) R

def affineVariable {n : Nat} (j : Fin (n + 1)) : APoly (R := R) n :=
  Fin.cases 1 (fun k => MvPolynomial.X k) j

def affineProduct {n : Nat} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : APoly (R := R) n :=
  ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
    MvPolynomial.C (A i j) * affineVariable j

end P06AffineCoefficient

namespace P06AffineDescent

/-- Product of the Frobenius-conjugate affine rows of a binary-field basis. -/
def normPolynomial {E : Type} [Field E] [Algebra (ZMod 2) E] {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) : MvPolynomial (Fin n) E :=
  P06AffineCoefficient.affineProduct
    (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))

end P06AffineDescent


