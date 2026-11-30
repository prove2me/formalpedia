-- Prove2me | solution 1 for Hadamard668.top_shift_distance_eq_lookup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:17:03.836266+00:00
-- url     : https://prove2.me/submissions/b09f63e0-55d2-40fe-90c3-97d7db0468be

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_40.hex_12.Thm_Hadamard668_topDistanceList_eq_hamming
import Theorems.hex_6b.hex_ce.Thm_Hadamard668_topDistanceList_eq_lookup


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t a q i : Nat}
    (ht : t < 4) (ha : a < 4) (hq : q < 4) (hi : i < 166) :
    hammingInt (topChunkList t q)
        (shiftList (directionBit a q) i (baseBlockList a q)) =
      topLookupList t a q i := by
  calc
    hammingInt (topChunkList t q)
        (shiftList (directionBit a q) i (baseBlockList a q)) =
      topDistanceList t a q i := by
        symm
        exact topDistanceList_eq_hamming hi
    _ = topLookupList t a q i :=
      topDistanceList_eq_lookup ht ha hq hi
end Hadamard668
