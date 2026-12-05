-- Prove2me | Definitions.hex_a1.hex_c5.Def_Helfgott_NumericsGoalBook
-- name    : Helfgott_NumericsGoalBook
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T12:46:08.368645+00:00
-- url     : https://prove2.me/theorems/a1c54233-0b98-5352-a45f-11e40b111d02
-- title:
--   Book-level numerical goal NumericsGoalBook
-- statement:
--   Mechanical restatement of NumericsGoal with the book-level closed forms.
-- source:
--   calr3/ternary-goldbach MinorArcs/MinorTotal.lean, NumericsGoal (book normalisation).

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics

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


