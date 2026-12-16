-- Prove2me | Definitions.hex_0f.hex_eb.Def_Helfgott_NumericsGoalBookGamma
-- name    : Helfgott_NumericsGoalBookGamma
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-16T02:33:24.013325+00:00
-- url     : https://prove2.me/theorems/0febd809-4b3c-5473-834a-46d3d3301fde

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma

open scoped BigOperators

namespace Helfgott

/-- The book-normalisation numerical statement: an admissible truncation level `r₂`
with `Mexprbook x r₂ ≤ 1.007` (same shape as `NumericsGoal`, with the book-level
definitions of `Def_Helfgott_MinorTotalNumerics`). -/
def NumericsGoalBook (x : ℝ) : Prop :=
  ∃ r₂ : ℕ, 150000 < r₂ ∧ (20000 * (r₂ : ℝ)) ^ 2 ≤ x / 784 ∧
    2 * (r₂ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ) ∧ (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6 ∧
    2.16e20 * r₂ ≤ 670 * (x / 49) ∧ cLbook (r₂ - 1) ≤ Dxbook x ∧ Mexprbook x r₂ ≤ 1.007

end Helfgott


