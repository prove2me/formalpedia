-- Prove2me | Definitions.hex_6f.hex_46.Def_EffectiveMordell_Arithmetic_SmoothCurve_instAlgebraField
-- name    : EffectiveMordell_Arithmetic_SmoothCurve_instAlgebraField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:12.918471+00:00
-- url     : https://prove2.me/theorems/6f46dff1-6571-5e7f-b9fb-a6dfb7c44c2e
-- title:
--   Constants algebra structure on curve function field
-- statement:
--   Instance making the function field of a smooth curve an algebra over the base field $F$ via its constant functions.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:87

import Mathlib
import Definitions.hex_c8.hex_c5.Def_Common_Arithmetic_SmoothCurve_constants
import Definitions.hex_49.hex_0c.Def_EffectiveMordell_Arithmetic_SmoothCurve_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : Algebra F C.field := (Common.Arithmetic.SmoothCurve.constants C.hom).toAlgebra


