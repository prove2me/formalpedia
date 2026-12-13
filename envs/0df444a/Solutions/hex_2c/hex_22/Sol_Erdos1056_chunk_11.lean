-- Prove2me | solution 1 for Erdos1056.chunk_11
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:03.420094+00:00
-- url     : https://prove2.me/submissions/a94f5b91-ef87-4631-afc6-8e109ec2382b

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 6815680 7864256, x) % 34614961 = 33551451 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
