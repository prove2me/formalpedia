-- Prove2me | solution 2 for p2m_norm1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:12:38.964525+00:00
-- url     : https://prove2.me/submissions/d1efcb74-bc1f-4f99-918d-a033d5e60671

import Mathlib
import Definitions.hex_18.hex_28.Def_VanderbeiLP_PathFollowing_PathFollowingMethod
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open Matrix VanderbeiLP.PathFollowing
open scoped VanderbeiLP.PathFollowing
theorem solution {k : ℕ} (v : Fin k → ℝ) : 0 ≤ norm1 v := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
