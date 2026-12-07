-- Prove2me | solution 2 for ExponentialJuliaSetMisiurewicz.differentiableOn_expIterate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:21.926535+00:00
-- url     : https://prove2.me/submissions/db133d9d-98ad-4dfa-9397-5ea53e333f1b

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Definitions.hex_df.hex_e7.Def_ExpChaotic_Basic
set_option autoImplicit true
open Function Filter Set Metric
open scoped Topology NNReal Uniformity
open ExponentialJuliaSetMisiurewicz
noncomputable section
theorem solution (n : ℕ) (s : Set ℂ) :
    DifferentiableOn ℂ (expIterate n) s := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id
