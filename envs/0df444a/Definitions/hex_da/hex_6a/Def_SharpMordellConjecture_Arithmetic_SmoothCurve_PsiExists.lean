-- Prove2me | Definitions.hex_da.hex_6a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PsiExists
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PsiExists
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:17.751197+00:00
-- url     : https://prove2.me/theorems/da6ac80d-3702-5249-85e5-4b29588cc8fa
-- title:
--   Existence of $\psi$
-- statement:
--   A statement that a height function of the form $\psi$ exists and is unique up to a bounded difference.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:702

import Mathlib
import Definitions.hex_e4.hex_7f.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsHeightOfPsi
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def PsiExists : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, IsHeightOfPsi γ n h ∧ ∀ h', IsHeightOfPsi γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus = γ → P.degree = n - 1 → |h' F P - h F P| ≤ c


