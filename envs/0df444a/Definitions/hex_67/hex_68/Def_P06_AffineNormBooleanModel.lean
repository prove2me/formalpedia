-- Prove2me | Definitions.hex_67.hex_68.Def_P06_AffineNormBooleanModel
-- name    : P06_AffineNormBooleanModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T16:26:54.063655+00:00
-- url     : https://prove2.me/theorems/6768b9b4-4161-590a-8041-61de1dd3fa07
-- title:
--   Binary affine norm and Boolean evaluation
-- statement:
--   The Frobenius-conjugate affine product of an F₂-basis, its full-squarefree coefficient index, and evaluation of variables at zero or one.
-- source:
--   P06-02:20261218T073321Z:01 (Boolean interpretation of the affine norm coefficient)

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

noncomputable section

namespace P06SquarefreeCoefficient

def fullMultiIndex (n : Nat) : Fin n →₀ Nat :=
  Finsupp.indicator Finset.univ (fun _ _ => 1)

end P06SquarefreeCoefficient

namespace P06AffineCoefficient

variable {R : Type} [CommRing R]

abbrev APoly (n : Nat) := MvPolynomial (Fin n) R

def affineVariable {n : Nat} (j : Fin (n + 1)) : APoly (R := R) n :=
  Fin.cases 1 (fun k => MvPolynomial.X k) j

def affineProduct {n : Nat} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : APoly (R := R) n :=
  ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
    MvPolynomial.C (A i j) * affineVariable j

end P06AffineCoefficient

namespace P06AffineBoolean

/-- Interpret each Boolean variable as zero or one in the field. -/
def boolValue {E : Type} [Field E] {n : Nat} (a : Fin n → Bool) (j : Fin n) : E :=
  if a j then 1 else 0

/-- Affine product of the Frobenius-conjugate rows of a binary-field basis. -/
def normPolynomial {E : Type} [Field E] [Algebra (ZMod 2) E] {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) : MvPolynomial (Fin n) E :=
  P06AffineCoefficient.affineProduct
    (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))

end P06AffineBoolean


