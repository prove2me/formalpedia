-- Prove2me | Definitions.hex_22.hex_8a.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_genus
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_genus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:05.867801+00:00
-- url     : https://prove2.me/theorems/228aef9b-58ae-55de-9a34-76f53778826d
-- title:
--   Genus of a smooth curve
-- statement:
--   The genus of a smooth curve, defined as the dimension over $F$ of its space of regular differential forms.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:46

import Mathlib
import Definitions.hex_45.hex_7b.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_forms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def genus : ℕ := finrank F C.forms


