-- Prove2me | solution 1 for Hadamard668.topPrefixList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:22:29.508995+00:00
-- url     : https://prove2.me/submissions/4865e578-9a74-4550-be86-693ccbddfab6

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t : Nat} (ht : t < 4) :
    (topPrefixList t).length = 4 := by
  interval_cases t <;> decide
end Hadamard668
