-- Prove2me | Definitions.hex_48.hex_2c.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_field
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_field
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:44.944235+00:00
-- url     : https://prove2.me/theorems/482c4115-bd0c-55c6-b0b6-6c0177105ad7
-- title:
--   Function field of a smooth curve
-- statement:
--   The function field of the underlying scheme of a smooth curve.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:40

import Mathlib
import Definitions.hex_41.hex_9e.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_instIsIntegralX

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

abbrev field : Type := C.X.functionField


