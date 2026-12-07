-- Prove2me | solution 2 for Hadamard668.corePairList_1_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:23.696642+00:00
-- url     : https://prove2.me/submissions/d1adb771-1f5d-443f-bbc4-d3ba526aa801

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : corePairCheckList 1 2 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
