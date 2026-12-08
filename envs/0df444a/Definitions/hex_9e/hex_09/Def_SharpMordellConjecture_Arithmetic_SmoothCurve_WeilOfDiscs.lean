-- Prove2me | Definitions.hex_9e.hex_09.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_WeilOfDiscs
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_WeilOfDiscs
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:58.58849+00:00
-- url     : https://prove2.me/theorems/9e09b50e-6fb8-5ab4-b834-41744a24e71b
-- title:
--   Weil height bounded by discriminant heights
-- statement:
--   A statement that heights from pointed families are bounded above by any discriminant height bound, up to a constant.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:649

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

def WeilOfDiscs : Prop := ∀ g n, 2 < 2 * g + n → ForHeights g n fun P w c => ∀ h, P.DiscLe h → w ≤ h + c


