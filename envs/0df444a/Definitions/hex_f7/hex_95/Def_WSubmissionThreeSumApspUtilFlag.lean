-- Prove2me | Definitions.hex_f7.hex_95.Def_WSubmissionThreeSumApspUtilFlag
-- name    : WSubmissionThreeSumApspUtilFlag
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:27:26.207166+00:00
-- url     : https://prove2.me/theorems/f795df4f-df72-5e4b-95a6-1542098b6ba4
-- title:
--   W module Submission.ThreeSumApsp.Util.Flag
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Mathlib.Algebra.Order.Ring.Int
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# The answer of a decision problem as a number

A routine for a decision problem returns 1 for yes and 0 for no: `flag p` is this number for the
proposition `p`.
-/


namespace ThreeSumApsp

open Classical in
/-- The answer of a decision problem as a number: 1 for yes, 0 for no. -/
noncomputable def flag (p : Prop) : ℤ := if p then 1 else 0

/-- The answer yes is written as 1. -/
theorem flag_of {p : Prop} (h : p) : flag p = 1 := if_pos h

/-- The answer no is written as 0. -/
theorem flag_of_not {p : Prop} (h : ¬ p) : flag p = 0 := if_neg h

/-- The number 1 means yes. -/
theorem flag_eq_one_iff {p : Prop} : flag p = 1 ↔ p := by
  by_cases h : p
  · exact iff_of_true (flag_of h) h
  · exact iff_of_false (by rw [flag_of_not h]; decide) h

/-- Equivalent questions have the same answer. -/
theorem flag_congr {p q : Prop} (h : p ↔ q) : flag p = flag q := by
  rw [propext h]

/-- An answer is 0 or 1. -/
theorem flag_mem (p : Prop) : 0 ≤ flag p ∧ flag p < 2 := by
  by_cases h : p
  · simp [flag_of h]
  · simp [flag_of_not h]

end ThreeSumApsp


