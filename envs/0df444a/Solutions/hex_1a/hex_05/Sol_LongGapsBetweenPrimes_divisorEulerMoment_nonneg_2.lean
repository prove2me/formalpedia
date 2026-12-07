-- Prove2me | solution 2 for LongGapsBetweenPrimes.divisorEulerMoment_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:59:45.43517+00:00
-- url     : https://prove2.me/submissions/dc35b73e-23c0-4674-91ab-c658fc34975b

import Mathlib
import Definitions.hex_eb.hex_5d.Def_LongGapsBetweenPrimes
set_option autoImplicit true
open LongGapsBetweenPrimes
noncomputable section
theorem solution (P : ℕ) (γ : ℝ) : 0 ≤ divisorEulerMoment P γ := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
