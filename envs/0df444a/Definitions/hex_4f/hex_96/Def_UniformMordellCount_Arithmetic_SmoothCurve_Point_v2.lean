-- Prove2me | Definitions.hex_4f.hex_96.Def_UniformMordellCount_Arithmetic_SmoothCurve_Point_v2
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_Point_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:50.158078+00:00
-- url     : https://prove2.me/theorems/4f9686ba-4960-5e4a-9d55-d96beb4aa879
-- title:
--   Rational points of a smooth curve
-- statement:
--   The type of sections of the curve over $\operatorname{Spec} F$, that is, morphisms $\operatorname{Spec} F\to C$ composing with the structure map to the identity.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:58

import Mathlib
import Definitions.hex_29.hex_38.Def_UniformMordellCount_Arithmetic_SmoothCurve_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}


