-- Prove2me | solution 1 for Erdos1056.chunk_33
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:08.141619+00:00
-- url     : https://prove2.me/submissions/947f9456-96d3-4d68-b4d2-0ce1e054aa7b

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 24811245 25859821, x) % 34614961 = 31884544 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
