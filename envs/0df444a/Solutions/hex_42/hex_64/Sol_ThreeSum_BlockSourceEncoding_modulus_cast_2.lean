-- Prove2me | solution 2 for ThreeSum.BlockSourceEncoding.modulus_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:26.254674+00:00
-- url     : https://prove2.me/submissions/77928dea-8037-432a-8b36-2b4b6346908d

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_04.hex_2f.Def_Submission_ThreeSum_LightSourceHistogram
import Definitions.hex_f5.hex_b4.Def_Submission_ThreeSum_BlockSourceEncoding
set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceEncoding
open Finset BlockEncoding GlobalEncoding LocalCoverBounds LightSourceResidues
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem solution (h J : ℕ) : (modulus h J : ℤ) = globalModulus h J := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
