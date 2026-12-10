-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.hairy_zero_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:37:19.628089+00:00
-- url     : https://prove2.me/submissions/785f673e-ca19-4e6c-9c25-7b54c8e315d0

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

theorem solution : conductance (hairyBipartite 0 3) = 5 / 9 := by
  unfold conductance properSets condSet edgesBetween vol; decide +kernel
