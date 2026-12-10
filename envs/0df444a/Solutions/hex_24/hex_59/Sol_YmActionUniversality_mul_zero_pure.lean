-- Prove2me | solution 1 for YmActionUniversality.mul_zero_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:46:23.285293+00:00
-- url     : https://prove2.me/submissions/ac11f5b4-e627-4b7f-918d-0f479f91405b

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality
theorem solution (a : Nat) : a * 0 = 0 := by
  simp
