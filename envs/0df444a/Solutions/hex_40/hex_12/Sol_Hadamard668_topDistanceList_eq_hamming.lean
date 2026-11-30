-- Prove2me | solution 1 for Hadamard668.topDistanceList_eq_hamming
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:51:30.106739+00:00
-- url     : https://prove2.me/submissions/351e2927-10b6-4b8c-b1de-b4b7497ab086

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t a q k : Nat}
    (hk : k < 166) :
    topDistanceList t a q k =
      hammingInt (topChunkList t q)
        (shiftList ((dirs668[a]!)[q]!) k ((bases668[a]!)[q]!)) := by
  simp [topDistanceList, topListTable, hk]
end Hadamard668
