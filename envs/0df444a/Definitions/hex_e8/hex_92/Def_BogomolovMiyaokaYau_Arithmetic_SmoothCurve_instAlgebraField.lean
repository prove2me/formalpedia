-- Prove2me | Definitions.hex_e8.hex_92.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_instAlgebraField
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_instAlgebraField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:56.20583+00:00
-- url     : https://prove2.me/theorems/e8928f52-1ac4-5d16-aacb-d86b6f298496
-- title:
--   Constants algebra structure on curve function field
-- statement:
--   Instance making the function field of a smooth curve an algebra over the base field $F$ via its constant functions.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:42

import Mathlib
import Definitions.hex_48.hex_2c.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_field
import Definitions.hex_c8.hex_c5.Def_Common_Arithmetic_SmoothCurve_constants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : Algebra F C.field := (Common.Arithmetic.SmoothCurve.constants C.hom).toAlgebra


