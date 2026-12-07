-- Prove2me | solution 2 for ThreeSum.WeightedEnumeration.digitCost_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:00.394044+00:00
-- url     : https://prove2.me/submissions/b44409ee-3f73-4bee-ae7d-67c1dee41d5e

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_22.hex_14.Def_Submission_Weighted_Enumeration
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedEnumeration
theorem solution : digitCost 1 = 512 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
