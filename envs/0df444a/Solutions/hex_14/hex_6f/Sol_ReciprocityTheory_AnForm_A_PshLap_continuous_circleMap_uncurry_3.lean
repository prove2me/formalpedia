-- Prove2me | solution 3 for ReciprocityTheory.AnForm.A.PshLap.continuous_circleMap_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:58.075508+00:00
-- url     : https://prove2.me/submissions/b50ce858-7de0-4eaf-8f9c-d5adc807a49c

import Mathlib
import Definitions.hex_06.hex_be.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshLap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology Real
open MeasureTheory Metric Set Filter Topology Real
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PshLap
noncomputable section
theorem solution : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold circleMap; first | fun_prop | continuity | measurability | simp_all | aesop)
