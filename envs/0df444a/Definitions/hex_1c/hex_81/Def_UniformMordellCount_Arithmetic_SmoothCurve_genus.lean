-- Prove2me | Definitions.hex_1c.hex_81.Def_UniformMordellCount_Arithmetic_SmoothCurve_genus
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_genus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:09.957628+00:00
-- url     : https://prove2.me/theorems/1c814ea1-447b-57a6-a0be-ac0e70e266f9
-- title:
--   Genus of a smooth curve
-- statement:
--   The genus of a smooth curve, defined as the dimension over $F$ of its space of regular differential forms.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:56

import Mathlib
import Definitions.hex_38.hex_3c.Def_UniformMordellCount_Arithmetic_SmoothCurve_forms_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def genus : ℕ := finrank F C.forms


