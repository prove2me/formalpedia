-- Prove2me | Definitions.hex_3d.hex_8c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscsOfWeil
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_DiscsOfWeil
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:01.46148+00:00
-- url     : https://prove2.me/theorems/3d8c306e-f073-5455-aeda-2adb19cea5ad
-- title:
--   Discriminant heights bounded by Weil heights
-- statement:
--   A statement that discriminant height bounds hold with the family height plus a constant.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:651

import Mathlib
import Definitions.hex_c2.hex_91.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_ForHeights
import Definitions.hex_85.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_DiscLe

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField Polynomial

def DiscsOfWeil : Prop := ∀ g n, 2 < 2 * g + n → ForHeights g n fun P w c => P.DiscLe (w + c)


