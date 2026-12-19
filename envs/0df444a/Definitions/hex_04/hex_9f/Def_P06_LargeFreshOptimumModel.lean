-- Prove2me | Definitions.hex_04.hex_9f.Def_P06_LargeFreshOptimumModel
-- name    : P06_LargeFreshOptimumModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T18:28:33.037463+00:00
-- url     : https://prove2.me/theorems/049f70eb-a7fa-59db-8142-945f07732ea8
-- title:
--   Large-fresh exact-four slot schedule and minimum
-- statement:
--   Defines slot-count feasibility for F≥3 and an explicit least fresh-variable count, using the published indexed old-stub matching model. This is a count architecture, not a completed formula.
-- source:
--   Combines an independent elementary arithmetic characterization and minimum with the public sharp indexed old-stub matching theorem.

import Definitions.hex_1b.hex_3a.Def_P06_UniformIndexedMaximumModel
import Mathlib.Data.Nat.Basic

/-- Slot-count schedules for the branch with at least three fresh variables.
`D` is the total old-stub deficit and `M` is the maximum number of old pairs.
This is a numerical schedule, not an end-to-end formula construction. -/
def LargeFreshSchedule (D M F : ℕ) : Prop :=
  3 ≤ F ∧ ∃ P S L : ℕ, P ≤ M ∧ D = 2 * P + S ∧ 4 * F = P + 2 * S + 3 * L

/-- The lower bound before enforcing the required residue modulo three. -/
def LargeFreshBase (D M : ℕ) : ℕ :=
  max 3 ((2 * D - 3 * M + 3) / 4)

/-- First number at or above the base with residue `2D` modulo three. -/
def LargeFreshMinimum (D M : ℕ) : ℕ :=
  LargeFreshBase D M + (2 * D + 3 - LargeFreshBase D M % 3) % 3


