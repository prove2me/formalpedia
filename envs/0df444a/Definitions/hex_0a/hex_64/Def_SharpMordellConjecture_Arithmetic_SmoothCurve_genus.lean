-- Prove2me | Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_genus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:32.555184+00:00
-- url     : https://prove2.me/theorems/0a64fc9e-6986-5530-a5d4-bac418b0f096
-- title:
--   Genus of a smooth curve
-- statement:
--   The genus of a smooth curve, defined as the dimension over $F$ of its space of regular differential forms.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:270

import Mathlib
import Definitions.hex_22.hex_db.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_forms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def genus : ℕ := finrank F C.forms


