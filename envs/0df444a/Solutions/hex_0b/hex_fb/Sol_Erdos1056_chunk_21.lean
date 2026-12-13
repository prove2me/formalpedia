-- Prove2me | solution 1 for Erdos1056.chunk_21
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:05.479076+00:00
-- url     : https://prove2.me/submissions/6857724a-2038-468a-87a6-8ba2f5d69d8e

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 14897944 15946520, x) % 34614961 = 15030795 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
