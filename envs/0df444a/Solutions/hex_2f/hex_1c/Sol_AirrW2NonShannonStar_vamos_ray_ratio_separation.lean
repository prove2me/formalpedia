-- Prove2me | solution 1 for AirrW2NonShannonStar.vamos_ray_ratio_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:28:54.549815+00:00
-- url     : https://prove2.me/submissions/229fd0f9-d2db-42e1-9d19-8c31af73b66c

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_a1.hex_a5.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

theorem solution (α : ℝ) :
    (5 * (5 * α - 3) + 14 * (2 * α - 1) ≥ 0 ↔ (29 : ℝ) / 53 ≤ α) ∧
    (8 * (5 * α - 3) + 23 * (2 * α - 1) ≥ 0 ↔ (47 : ℝ) / 86 ≤ α) ∧
    ((6 : ℝ) / 11 < (47 : ℝ) / 86 ∧ (47 : ℝ) / 86 < (29 : ℝ) / 53) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> linarith
