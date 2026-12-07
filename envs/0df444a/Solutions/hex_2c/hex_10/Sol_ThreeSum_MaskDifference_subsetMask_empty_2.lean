-- Prove2me | solution 2 for ThreeSum.MaskDifference.subsetMask_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:45.901642+00:00
-- url     : https://prove2.me/submissions/a0d9d25b-ce2c-4af2-b343-5a2265b10384

import Definitions.hex_1c.hex_e0.Def_Submission_ThreeSum_SubsetAddress
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
set_option autoImplicit false
open ThreeSum ThreeSum.MaskDifference
open Finset ThreeSum.SubsetAddress
theorem solution (L : ℕ) : subsetMask (∅ : Finset (Fin L)) = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
