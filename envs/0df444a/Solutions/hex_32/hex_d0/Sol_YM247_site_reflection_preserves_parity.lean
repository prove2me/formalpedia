-- Prove2me | solution 1 for YM247.site_reflection_preserves_parity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:14.919289+00:00
-- url     : https://prove2.me/submissions/9bb83a28-1896-4529-b9aa-7a7a6d1d5dbe

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (c x : Int) :
    (2 * c - x) % 2 = x % 2 := by
  omega
