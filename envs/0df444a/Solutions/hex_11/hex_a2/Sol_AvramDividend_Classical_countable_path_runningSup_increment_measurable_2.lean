-- Prove2me | solution 2 for AvramDividend.Classical.countable_path_runningSup_increment_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:30.335235+00:00
-- url     : https://prove2.me/submissions/d0064ed5-fd45-4767-8377-16ff750f2de1

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.ENNReal.Basic

open MeasureTheory
open scoped NNReal ENNReal
theorem solution (times : ℕ → ℝ≥0) :
    Measurable (fun f : ℝ≥0 → ℝ =>
      ⨆ n : ℕ, ENNReal.ofReal (f (times n) - f 0)) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
