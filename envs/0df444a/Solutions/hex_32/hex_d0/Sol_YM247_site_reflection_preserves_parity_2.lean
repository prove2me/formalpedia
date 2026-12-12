-- Prove2me | solution 2 for YM247.site_reflection_preserves_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:24:55.175894+00:00
-- url     : https://prove2.me/submissions/314a377b-498a-4e6b-b7aa-9fec9224c79e

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (c x : Int) :
    (2 * c - x) % 2 = x % 2 := by
  omega
