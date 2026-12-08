-- Prove2me | Definitions.hex_8b.hex_a4.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_genus
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_genus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:12.939482+00:00
-- url     : https://prove2.me/theorems/8ba43767-2b66-5712-921b-c15c06df773f
-- title:
--   Genus of a smooth curve
-- statement:
--   The genus of a smooth curve, defined as the dimension over $F$ of its space of regular differential forms.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:73

import Mathlib
import Definitions.hex_f5.hex_e5.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_forms_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def genus : ℕ := finrank F C.forms


