-- Prove2me | Definitions.hex_80.hex_fe.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_instAlgebraField
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_instAlgebraField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:05.215612+00:00
-- url     : https://prove2.me/theorems/80fefb2a-024f-529a-94d5-68db06088035
-- title:
--   Constants algebra structure on curve function field
-- statement:
--   Instance making the function field of a smooth curve an algebra over the base field $F$ via its constant functions.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:80

import Mathlib
import Definitions.hex_c8.hex_c5.Def_Common_Arithmetic_SmoothCurve_constants
import Definitions.hex_02.hex_03.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : Algebra F C.field := (Common.Arithmetic.SmoothCurve.constants C.hom).toAlgebra


