-- Prove2me | solution 2 for ThreeSum.BandRawA.count_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:00.854756+00:00
-- url     : https://prove2.me/submissions/3dbe9888-0472-4325-b397-fc1c4f62e941

import Mathlib
import Definitions.hex_78.hex_ce.Def_Submission_ThreeSum_BandCandidateRowsMemory
import Definitions.hex_50.hex_48.Def_Submission_ThreeSum_BandPartition
import Definitions.hex_61.hex_18.Def_Submission_ThreeSum_BandRawA
set_option autoImplicit false
open ThreeSum ThreeSum.BandRawA
open BandCandidateRows BandEnumeration BandPartition
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
theorem solution (n g : ℕ) (rs : List Record) : count n g rs 0=0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold count; first | rfl | simp_all | ring | omega | grind | aesop)
