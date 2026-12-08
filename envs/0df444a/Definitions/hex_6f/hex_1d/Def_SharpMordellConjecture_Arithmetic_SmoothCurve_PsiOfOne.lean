-- Prove2me | Definitions.hex_6f.hex_1d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PsiOfOne
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PsiOfOne
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:08.682275+00:00
-- url     : https://prove2.me/theorems/6f1da995-208f-5bf9-931e-f061b258e126
-- title:
--   Height of $\psi$ from the first family
-- statement:
--   A statement that every height in the first sense is also a height of $\psi$ in the second sense.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:717

import Mathlib
import Definitions.hex_e4.hex_7f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsHeightOfPsi
import Definitions.hex_de.hex_50.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPsiHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def PsiOfOne : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPsiHeight γ n h → IsHeightOfPsi γ n h


