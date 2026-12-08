-- Prove2me | Definitions.hex_8c.hex_78.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_Point
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_Point
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:57.081342+00:00
-- url     : https://prove2.me/theorems/8c78016a-02b2-50b8-ae7e-5c97096bb06c
-- title:
--   Rational points of a smooth curve
-- statement:
--   The type of sections of the curve over $\operatorname{Spec} F$, that is, morphisms $\operatorname{Spec} F\to C$ composing with the structure map to the identity.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:86

import Mathlib
import Definitions.hex_90.hex_3b.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}


