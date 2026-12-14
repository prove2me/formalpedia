-- Prove2me | solution 2 for ThreeSum.BandRawA.firstRows_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:51.785121+00:00
-- url     : https://prove2.me/submissions/6a93ed7c-74ed-49bd-bd03-398941f71f7c

import Mathlib
import Definitions.hex_78.hex_ce.Def_Submission_ThreeSum_BandCandidateRowsMemory
import Definitions.hex_50.hex_48.Def_Submission_ThreeSum_BandPartition
import Definitions.hex_61.hex_18.Def_Submission_ThreeSum_BandRawA
set_option autoImplicit false
open ThreeSum ThreeSum.BandRawA
open BandCandidateRows BandEnumeration BandPartition
set_option maxHeartbeats 120000
set_option maxRecDepth 7000
theorem solution (n g : ℕ) (rs : List Record) : firstRows n g rs 0=[] := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
