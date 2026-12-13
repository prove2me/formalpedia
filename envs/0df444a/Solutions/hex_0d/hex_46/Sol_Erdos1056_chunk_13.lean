-- Prove2me | solution 1 for Erdos1056.chunk_13
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:18.284844+00:00
-- url     : https://prove2.me/submissions/b541f98c-a9d0-480c-b070-536d9ffd9a3a

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 8912832 9961408, x) % 34614961 = 28365985 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
