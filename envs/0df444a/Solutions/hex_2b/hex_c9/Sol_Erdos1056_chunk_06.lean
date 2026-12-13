-- Prove2me | solution 1 for Erdos1056.chunk_06
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:14:31.365497+00:00
-- url     : https://prove2.me/submissions/e6f8930a-4d83-4714-aa08-0a58f8d2ff59

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 3439000 3614661, x) % 34614961 = 1 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
