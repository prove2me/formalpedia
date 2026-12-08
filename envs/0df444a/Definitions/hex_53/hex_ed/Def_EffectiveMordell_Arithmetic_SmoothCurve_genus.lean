-- Prove2me | Definitions.hex_53.hex_ed.Def_EffectiveMordell_Arithmetic_SmoothCurve_genus
-- name    : EffectiveMordell_Arithmetic_SmoothCurve_genus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:17.955558+00:00
-- url     : https://prove2.me/theorems/53edc60e-2390-582a-b2d1-5bf6bd4ee2d4
-- title:
--   Genus of a smooth curve
-- statement:
--   The genus of a smooth curve, defined as the dimension over $F$ of its space of regular differential forms.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:91

import Mathlib
import Definitions.hex_db.hex_d9.Def_EffectiveMordell_Arithmetic_SmoothCurve_forms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def genus : ℕ := finrank F C.forms


