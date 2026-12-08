-- Prove2me | Definitions.hex_ae.hex_d5.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellWith
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:47.290869+00:00
-- url     : https://prove2.me/theorems/aed53f16-cb3e-5dba-91ed-0ee11d90cfd7
-- title:
--   Sharp Mordell with a given constant
-- statement:
--   A statement that heights of the form $\psi$ are bounded by $(1 + 1/(s+1))$ times the conductor plus $G(s)$ plus a constant.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:656

import Mathlib
import Definitions.hex_de.hex_50.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPsiHeight
import Definitions.hex_c4.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField Polynomial

def SharpMordellWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPsiHeight γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s + c


