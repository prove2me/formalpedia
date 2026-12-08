-- Prove2me | Definitions.hex_34.hex_9a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellAll
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellAll
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:59.187366+00:00
-- url     : https://prove2.me/theorems/349a253e-6900-5e26-9a23-1e04ccd827a8
-- title:
--   Sharp Mordell for all families
-- statement:
--   A statement that heights of the form $\psi$ are bounded by $(1+\epsilon)$ times the conductor plus a constant.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:705

import Mathlib
import Definitions.hex_e4.hex_7f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsHeightOfPsi
import Definitions.hex_c4.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def SharpMordellAll : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsHeightOfPsi γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 →
    h F P ≤ (1 + ε) * P.conductor + C


