-- Prove2me | solution 2 for RhinViola.unitIntervalMonomialIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:16.170644+00:00
-- url     : https://prove2.me/submissions/f60c91f3-f13f-4888-b071-6d79fd1d28b8

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
theorem solution (n : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ n) =
      (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
