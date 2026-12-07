-- Prove2me | solution 2 for Hadamard668.corePairList_0_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:24.805859+00:00
-- url     : https://prove2.me/submissions/bb8776cc-3f51-418f-82d3-cdc84c62c7cf

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : corePairCheckList 0 0 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
