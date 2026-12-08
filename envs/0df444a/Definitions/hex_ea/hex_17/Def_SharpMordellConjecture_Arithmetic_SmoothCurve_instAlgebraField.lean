-- Prove2me | Definitions.hex_ea.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraField
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:34.807629+00:00
-- url     : https://prove2.me/theorems/ea17c544-5e15-599c-a901-6b69d1a9dea9
-- title:
--   Constants algebra structure on curve function field
-- statement:
--   Instance making the function field of a smooth curve an algebra over the base field $F$ via its constant functions.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:266

import Mathlib
import Definitions.hex_c8.hex_c5.Def_Common_Arithmetic_SmoothCurve_constants
import Definitions.hex_f0.hex_7a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : Algebra F C.field := (Common.Arithmetic.SmoothCurve.constants C.hom).toAlgebra


