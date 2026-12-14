-- Prove2me | Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
-- name    : FourCubesMinimum_FourCubes_PolynomialShear
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:27:49.966996+00:00
-- url     : https://prove2.me/theorems/01126a09-1228-53ac-9db1-4d2708040582
-- title:
--   Polynomial shear and distinguished variable
-- statement:
--   For coefficients c in a commutative ring, defines the polynomial algebra automorphism sending the distinguished variable X₀ to itself and each remaining variable Xᵢ to Xᵢ+cᵢX₀. The inverse uses −c. Composing with the finite-variable polynomial equivalence presents the sheared polynomial as univariate in X₀ with polynomial coefficients.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/PolynomialShear.lean

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false




namespace IntegerBoxSieve

open MvPolynomial

/-- Replace each free coordinate by itself plus a fixed multiple of the
distinguished coordinate. The inverse uses the negated multiples. -/
noncomputable def shearEquiv {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin (n+1)) R :=
  AlgEquiv.ofAlgHom
    (aeval (Fin.cases (X 0) (fun i => X i.succ + C (c i) * X 0)))
    (aeval (Fin.cases (X 0) (fun i => X i.succ - C (c i) * X 0)))
    (by ext i; cases i using Fin.cases <;> simp)
    (by ext i; cases i using Fin.cases <;> simp)





/-- First apply the shear, then treat its distinguished coordinate as
the univariate variable. -/
noncomputable def shearedPolynomial {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (shearEquiv c).trans (finSuccEquiv R n)













end IntegerBoxSieve


