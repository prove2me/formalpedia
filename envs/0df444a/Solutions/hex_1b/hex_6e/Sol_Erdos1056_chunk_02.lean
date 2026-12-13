-- Prove2me | solution 1 for Erdos1056.chunk_02
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:14:31.423647+00:00
-- url     : https://prove2.me/submissions/0943918c-0cd4-4631-9ddd-7e8856a8f55e

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 291445 1119645, x) % 34614961 = 1 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
