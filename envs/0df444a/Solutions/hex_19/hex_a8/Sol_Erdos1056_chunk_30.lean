-- Prove2me | solution 1 for Erdos1056.chunk_30
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:52.564695+00:00
-- url     : https://prove2.me/submissions/d4060129-2812-49ad-9fee-bd8b968c7c3e

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 22066704 23115280, x) % 34614961 = 17579511 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
