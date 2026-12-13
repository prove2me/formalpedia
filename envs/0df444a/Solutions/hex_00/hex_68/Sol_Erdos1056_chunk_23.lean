-- Prove2me | solution 1 for Erdos1056.chunk_23
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:05.657215+00:00
-- url     : https://prove2.me/submissions/e5c51411-8d2f-4979-8386-586a3ddfa196

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 16995096 18043672, x) % 34614961 = 20449558 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
