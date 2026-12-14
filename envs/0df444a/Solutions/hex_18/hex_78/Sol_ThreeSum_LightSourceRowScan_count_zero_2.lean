-- Prove2me | solution 2 for ThreeSum.LightSourceRowScan.count_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:44.238065+00:00
-- url     : https://prove2.me/submissions/d9674cc1-e96d-42fd-88bb-671a54f6c96d

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_2c.hex_8b.Def_Submission_ThreeSum_LightMaskBits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_12.hex_f5.Def_Submission_ThreeSum_LightSourceRowScan
set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceRowScan
open Light Finset
open scoped BigOperators
set_option maxHeartbeats 120000
set_option maxRecDepth 10000
theorem solution (bits : ℕ → ℕ) : count bits 0=0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
