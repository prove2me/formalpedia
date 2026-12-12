-- Prove2me | solution 1 for RleRelaxationV3.qLe_max_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:54:56.027288+00:00
-- url     : https://prove2.me/submissions/5f0a673a-53fb-44cb-84fe-b727535cf1b7

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a b : Q) : qLe a (qMax a b) := by
  unfold qMax
  split
  · assumption
  · exact Int.le_refl _
