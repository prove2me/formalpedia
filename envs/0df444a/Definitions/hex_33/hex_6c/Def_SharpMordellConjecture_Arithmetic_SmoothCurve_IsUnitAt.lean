-- Prove2me | Definitions.hex_33.hex_6c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsUnitAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsUnitAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:54.080777+00:00
-- url     : https://prove2.me/theorems/336c76a1-8ebc-5c72-82e4-3509764fdc42
-- title:
--   Function is a unit at a point
-- statement:
--   A predicate that a nonzero function and its inverse both lie in the local ring at the point.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:475

import Mathlib
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsUnitAt (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ Common.Arithmetic.SmoothCurve.localRing y ∧ f⁻¹ ∈ Common.Arithmetic.SmoothCurve.localRing y


