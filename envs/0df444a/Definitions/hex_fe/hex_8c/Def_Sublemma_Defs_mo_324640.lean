-- Prove2me | Definitions.hex_fe.hex_8c.Def_Sublemma_Defs_mo_324640
-- name    : Sublemma_Defs_mo_324640
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:17.923431+00:00
-- url     : https://prove2.me/theorems/fe8ccf7f-d74e-5c8f-85ea-8ba01fe28401
-- title:
--   Definitions for The Hessian and catalecticant of a binary quartic
-- statement:
--   Supporting definitions for The Hessian and catalecticant of a binary quartic.
-- source:
--   https://mathoverflow.net/questions/324640

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mo_324640
open MvPolynomial

noncomputable def quartic {K : Type*} [Field K] (a b c d e : K) : MvPolynomial (Fin 2) K :=
  C a * X 0 ^ 4 + C b * X 0 ^ 3 * X 1 + C c * X 0 ^ 2 * X 1 ^ 2 + C d * X 0 * X 1 ^ 3 +
    C e * X 1 ^ 4

noncomputable def hessDet {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - pderiv 0 (pderiv 1 f) ^ 2

def explicitH {K : Type*} [Field K] (a b c d e x y : K) : K :=
  x ^ 4 * (8 * a * c - 3 * b ^ 2) - 2 * x ^ 2 * y ^ 2 * (-24 * a * e - 3 * b * d + 2 * c ^ 2)
    - 4 * x ^ 3 * y * (b * c - 6 * a * d) - 4 * x * y ^ 3 * (c * d - 6 * b * e)
    - y ^ 4 * (3 * d ^ 2 - 8 * c * e)

def cat {K : Type*} [Field K] (a b c d e : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a, b / 4, c / 6; b / 4, c / 6, d / 4; c / 6, d / 4, e]

def minorMatrix {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (A.submatrix i.succAbove j.succAbove).det

def gM {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K) (x y : K) : K :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * y ^ (4 - (i : ℕ) - (j : ℕ)) * x ^ ((i : ℕ) + (j : ℕ))
end Sublemma.Defs.mo_324640


