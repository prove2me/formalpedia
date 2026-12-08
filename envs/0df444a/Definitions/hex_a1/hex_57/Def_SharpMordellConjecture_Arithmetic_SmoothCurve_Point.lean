-- Prove2me | Definitions.hex_a1.hex_57.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Point
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Point
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.901756+00:00
-- url     : https://prove2.me/theorems/a1570369-0d8c-53e5-b49c-6807fca3b89e
-- title:
--   Rational points of a smooth curve
-- statement:
--   The type of sections of the curve over $\operatorname{Spec} F$, that is, morphisms $\operatorname{Spec} F\to C$ composing with the structure map to the identity.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:272

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}


