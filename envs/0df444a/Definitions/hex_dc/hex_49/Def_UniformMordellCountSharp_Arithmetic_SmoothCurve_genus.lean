-- Prove2me | Definitions.hex_dc.hex_49.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_genus
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_genus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:01.94148+00:00
-- url     : https://prove2.me/theorems/dc497999-35d8-593b-b1f6-fc6700d49acf
-- title:
--   Genus of a smooth curve
-- statement:
--   The genus of a smooth curve, defined as the dimension over $F$ of its space of regular differential forms.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:84

import Mathlib
import Definitions.hex_0b.hex_56.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_forms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def genus : ℕ := finrank F C.forms


