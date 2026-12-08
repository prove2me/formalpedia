-- Prove2me | Definitions.hex_38.hex_a4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsValue
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsValue
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:35.505434+00:00
-- url     : https://prove2.me/theorems/38a45f8f-0fe6-5530-8a35-168ce7134cec
-- title:
--   Value of an expansion at a point
-- statement:
--   A predicate that a character on the regular ring is given by evaluating at a point, matching functions modulo vanishing at that point.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:354

import Mathlib
import Definitions.hex_52.hex_db.Def_SharpMordellConjecture_Arithmetic_MilnorWood_regularOff
import Definitions.hex_dd.hex_c6.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Point_centre
import Definitions.hex_99.hex_77.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_VanishesAt
import Definitions.hex_ea.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries
variable {F : Type} [Field F]

def IsValue {C : SmoothCurve F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.Point) (χ : regularOff j →ₐ[F] F) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → VanishesAt y.centre (f - algebraMap F _ (χ a))


