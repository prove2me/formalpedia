-- Prove2me | solution 1 for Hadamard668.corePairList_1_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:56:53.999034+00:00
-- url     : https://prove2.me/submissions/40a2b72f-a32d-4a94-88b0-255400197c71

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 1 2 = true := by
  decide
end Hadamard668
