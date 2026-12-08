-- Prove2me | Definitions.hex_e9.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellExplicit
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellExplicit
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:02.690579+00:00
-- url     : https://prove2.me/theorems/e9174d65-bc5b-5121-ad96-56edb2b39f9f
-- title:
--   Explicit sharp Mordell
-- statement:
--   A statement that the discriminant height is a height of $\psi$ and obeys an explicit bound with $\epsilon$ and $G(s)$ in terms of the conductor.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:742

import Mathlib
import Definitions.hex_e4.hex_7f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsHeightOfPsi
import Definitions.hex_c4.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
import Definitions.hex_e5.hex_c9.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_discHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
namespace Arithmetic.SmoothCurve
open Module NumberField

def SharpMordellExplicit (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsHeightOfPsi γ n discHeight ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 → discHeight F P ≤ (1 + ε) * P.conductor + G s


