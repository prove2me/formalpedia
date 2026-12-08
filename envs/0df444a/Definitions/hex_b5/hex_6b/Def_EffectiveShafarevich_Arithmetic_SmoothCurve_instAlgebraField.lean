-- Prove2me | Definitions.hex_b5.hex_6b.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_instAlgebraField
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_instAlgebraField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:43.490808+00:00
-- url     : https://prove2.me/theorems/b56be704-b55f-5722-8701-6a556164972a
-- title:
--   Constants algebra structure on curve function field
-- statement:
--   Instance making the function field of a smooth curve an algebra over the base field $F$ via its constant functions.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:69

import Mathlib
import Definitions.hex_c8.hex_c5.Def_Common_Arithmetic_SmoothCurve_constants
import Definitions.hex_3d.hex_43.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_field_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : Algebra F C.field := (Common.Arithmetic.SmoothCurve.constants C.hom).toAlgebra


