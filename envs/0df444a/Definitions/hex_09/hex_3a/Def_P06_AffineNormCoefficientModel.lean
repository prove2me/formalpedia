-- Prove2me | Definitions.hex_09.hex_3a.Def_P06_AffineNormCoefficientModel
-- name    : P06_AffineNormCoefficientModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T16:14:27.880454+00:00
-- url     : https://prove2.me/theorems/093ab187-3c88-5813-9fde-03ec95f25179
-- title:
--   Affine row product and its squarefree coefficient
-- statement:
--   The product of affine rows of a square matrix with a distinguished constant column, together with the multi-index having exponent one for every nonconstant variable.
-- source:
--   P06-02:20261218T073321Z:01 (affine norm full-squarefree coefficient calculation)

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

/-- Column zero is the constant term; column `j.succ` is variable `j`. -/
def affineVariable {n : Nat} (j : Fin (n + 1)) : APoly (R := R) n :=
  Fin.cases 1 (fun k => MvPolynomial.X k) j

/-- Product of the affine rows of a square matrix. -/
def affineProduct {n : Nat} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : APoly (R := R) n :=
  ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
    MvPolynomial.C (A i j) * affineVariable j

end P06AffineCoefficient


