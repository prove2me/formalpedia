-- Prove2me | solution 1 for Hadamard668.hammingInt_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:01:36.080792+00:00
-- url     : https://prove2.me/submissions/d66a40db-2fce-4156-940a-5157f180d444

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs ys us vs : List ℤ}
    (h : xs.length = ys.length) :
    hammingInt (xs ++ us) (ys ++ vs) =
      hammingInt xs ys + hammingInt us vs := by
  unfold hammingInt
  rw [List.zipWith_append h]
  simp [List.sum_append]
end Hadamard668
