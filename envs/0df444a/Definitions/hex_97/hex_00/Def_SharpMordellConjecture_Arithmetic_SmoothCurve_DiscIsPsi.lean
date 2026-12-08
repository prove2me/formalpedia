-- Prove2me | Definitions.hex_97.hex_00.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscIsPsi
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_DiscIsPsi
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:24.403688+00:00
-- url     : https://prove2.me/theorems/9700bf4a-7e43-5579-be4f-b92076f407af
-- title:
--   Discriminant height equals $\psi$
-- statement:
--   A statement that the discriminant height is a height of the form $\psi$ in the relevant range.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:729

import Mathlib
import Definitions.hex_e4.hex_7f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsHeightOfPsi
import Definitions.hex_e5.hex_c9.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_discHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def DiscIsPsi : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsHeightOfPsi γ n discHeight


