-- Prove2me | Definitions.hex_4c.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellAllWith
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellAllWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:39.508917+00:00
-- url     : https://prove2.me/theorems/4c64fb92-4bcc-5a41-8b29-38efc048e375
-- title:
--   Sharp Mordell for all families, explicit
-- statement:
--   A statement bounding heights of the form $\psi$ by $(1 + 1/(s+1))$ times the conductor plus $G(s)$ plus a constant.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:713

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

def SharpMordellAllWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsHeightOfPsi γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s + c


