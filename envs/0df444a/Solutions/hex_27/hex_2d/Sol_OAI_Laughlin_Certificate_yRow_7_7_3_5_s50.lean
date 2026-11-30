-- Prove2me | solution 1 for OAI.Laughlin.Certificate.yRow_7_7_3_5_s50
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-31T19:02:48.565029+00:00
-- url     : https://prove2.me/submissions/1069933b-6a9f-4006-8cba-1f264a8f1a19

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_e1.hex_e2.Def_OAIQ050L001

open OAI OAI.Laughlin.Certificate

theorem solution :
    yRow 7 7 3 (rows[5]!) = (51986196748062068309475 / 67108864 : ℚ) := by
  decide +kernel
