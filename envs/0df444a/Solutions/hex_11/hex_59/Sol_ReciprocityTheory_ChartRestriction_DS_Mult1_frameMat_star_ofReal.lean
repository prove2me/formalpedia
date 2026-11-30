-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.frameMat_star_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:11:44.153542+00:00
-- url     : https://prove2.me/submissions/754770a4-ebc3-4d0c-82e8-832609290677

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic


set_option autoImplicit false

theorem solution (x : ℝ) : star ((x : ℝ) : ℂ) = (x : ℂ) := by
  simp
