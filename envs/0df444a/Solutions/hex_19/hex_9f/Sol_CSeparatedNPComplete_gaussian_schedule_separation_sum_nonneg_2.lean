-- Prove2me | solution 2 for CSeparatedNPComplete.gaussian_schedule_separation_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:54.110154+00:00
-- url     : https://prove2.me/submissions/d3fca888-12ca-4068-a485-75227a854097

module
public import Definitions.hex_80.hex_fb.Def_CSeparatedNPComplete_PartitionDefs
public import Mathlib.Tactic
public import Definitions.hex_21.hex_78.Def_CSeparatedNPComplete_PartitionBasic
set_option autoImplicit true
@[expose] public section
public section
open CSeparatedNPComplete
theorem solution (m : ℝ) (i k : Nat) :
    0 ≤ gaussian_schedule_separation_sum m i k := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
