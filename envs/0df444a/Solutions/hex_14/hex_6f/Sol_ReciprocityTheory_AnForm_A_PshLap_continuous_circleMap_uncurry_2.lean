-- Prove2me | solution 2 for ReciprocityTheory.AnForm.A.PshLap.continuous_circleMap_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:12.869573+00:00
-- url     : https://prove2.me/submissions/c19e501a-7dec-49e6-9e60-011cff385390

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
