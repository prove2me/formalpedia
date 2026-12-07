-- Prove2me | solution 2 for Hadamard668.corePairList_0_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:24.780073+00:00
-- url     : https://prove2.me/submissions/04a553ae-2319-4114-9d96-78576b6a23b5

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : corePairCheckList 0 2 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
