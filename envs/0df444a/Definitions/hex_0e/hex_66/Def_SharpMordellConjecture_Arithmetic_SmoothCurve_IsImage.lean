-- Prove2me | Definitions.hex_0e.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsImage
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsImage
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:29.074775+00:00
-- url     : https://prove2.me/theorems/0e664884-97b4-566f-ac17-9f98ad4b8e51
-- title:
--   Image of a tuple of functions
-- statement:
--   A predicate that a tuple of field elements is the value at a point of a tuple of functions, after scaling by a common function, and is nonzero.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:483

import Mathlib
import Definitions.hex_52.hex_60.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Value

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsImage {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, Value p (u * s i) (a i)


