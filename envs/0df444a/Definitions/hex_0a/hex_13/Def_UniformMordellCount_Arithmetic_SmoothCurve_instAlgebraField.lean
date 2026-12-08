-- Prove2me | Definitions.hex_0a.hex_13.Def_UniformMordellCount_Arithmetic_SmoothCurve_instAlgebraField
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_instAlgebraField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:42.589982+00:00
-- url     : https://prove2.me/theorems/0a13e4a0-31f8-5026-96bb-6cc61f747717
-- title:
--   Constants algebra structure on curve function field
-- statement:
--   Instance making the function field of a smooth curve an algebra over the base field $F$ via its constant functions.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:52

import Mathlib
import Definitions.hex_c8.hex_c5.Def_Common_Arithmetic_SmoothCurve_constants
import Definitions.hex_58.hex_ef.Def_UniformMordellCount_Arithmetic_SmoothCurve_field_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : Algebra F C.field := (Common.Arithmetic.SmoothCurve.constants C.hom).toAlgebra


