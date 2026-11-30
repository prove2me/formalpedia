-- Prove2me | solution 1 for Hadamard668.topChunkList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:22:20.365886+00:00
-- url     : https://prove2.me/submissions/606eb016-ff8f-48bc-8fc9-3dc974cae575

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t q : Nat} (ht : t < 4) (hq : q < 4) :
    (topChunkList t q).length = 166 := by
  interval_cases t <;> interval_cases q <;> decide
end Hadamard668
