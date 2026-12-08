-- Prove2me | Definitions.hex_95.hex_2a.Def_Common_Arithmetic_SmoothCurve_jacobianWith
-- name    : Common_Arithmetic_SmoothCurve_jacobianWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:45.984202+00:00
-- url     : https://prove2.me/theorems/952a2e04-5314-5cd2-a9c0-0c68bba4d009
-- title:
--   Jacobian determinant relative to a polynomial
-- statement:
--   The determinant of the matrix of partial derivatives of a polynomial together with a tuple of $n$ polynomials in $n+1$ variables.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:105 (identical copy shared by BogomolovMiyaokaYau.lean, SharpMordellConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobianWith {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det


