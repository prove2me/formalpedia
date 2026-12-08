-- Prove2me | Definitions.hex_2f.hex_8b.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordell
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordell
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:33.36296+00:00
-- url     : https://prove2.me/theorems/2f8b1798-e6b0-5608-af8b-245d8609ccac
-- title:
--   Sharp Mordell inequality
-- statement:
--   A statement that heights $h$ of the form $\psi$ are bounded by $(1+\epsilon)$ times the conductor plus a constant, for suitable genus, degree, and field degree bounds.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:624

import Mathlib
import Definitions.hex_de.hex_50.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPsiHeight
import Definitions.hex_c4.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_conductor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def SharpMordell : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsPsiHeight γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 →
    h F P ≤ (1 + ε) * P.conductor + C


