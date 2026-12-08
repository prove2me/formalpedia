-- Prove2me | Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:50.144508+00:00
-- url     : https://prove2.me/theorems/be3e289f-a5d6-5bf6-a667-e814a8712c09
-- title:
--   Pointed curve with divisor
-- statement:
--   A structure consisting of a smooth curve, a marked point, and a finite set of closed points not containing the centre of the marked point.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:331

import Mathlib
import Definitions.hex_dd.hex_c6.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Point_centre

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries
variable {F : Type} [Field F]

variable (F) in
structure Pair : Type 1 where
  C : SmoothCurve F
  x : C.Point
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.centre ∉ Δ


