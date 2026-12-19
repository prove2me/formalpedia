-- Prove2me | solution 1 for AirrW2NonShannonStar.matus_ratio_ge_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:28:27.266481+00:00
-- url     : https://prove2.me/submissions/587f558a-72a4-49f0-b538-01fa08794aa7

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_a1.hex_a5.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

theorem solution (s : ℕ) (hs : 1 ≤ s) :
    (14 : ℝ) / 5 < 3 ∧ (3 : ℝ) ≤ matusRatio s := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  constructor
  · linarith
  · unfold matusRatio
    rw [le_div_iff₀ hs0]
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
