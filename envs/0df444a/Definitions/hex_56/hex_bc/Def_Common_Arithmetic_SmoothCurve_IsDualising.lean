-- Prove2me | Definitions.hex_56.hex_bc.Def_Common_Arithmetic_SmoothCurve_IsDualising
-- name    : Common_Arithmetic_SmoothCurve_IsDualising
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:33.641674+00:00
-- url     : https://prove2.me/theorems/56bc2a29-3e7d-5d95-93a0-37d233a8d4cb
-- title:
--   Dualising derivation
-- statement:
--   A predicate saying a derivation on $B$ over $A$ agrees with the Jacobian derivative for some presentation of $B$ by $n+1$ generators and $n$ relations.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:108 (identical copy shared by BogomolovMiyaokaYau.lean, SharpMordellConjecture.lean)

import Mathlib
import Definitions.hex_95.hex_2a.Def_Common_Arithmetic_SmoothCurve_jacobianWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def IsDualising (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p)


