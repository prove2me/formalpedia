-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:56:27.855301+00:00
-- url     : https://prove2.me/submissions/100a86f2-df21-46f0-b970-9bd8b928d5b3

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution : sqPart 1 = 1 := by
  rw [sqPart]
