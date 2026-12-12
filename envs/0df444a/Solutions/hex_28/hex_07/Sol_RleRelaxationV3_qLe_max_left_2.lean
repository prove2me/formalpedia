-- Prove2me | solution 2 for RleRelaxationV3.qLe_max_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:56:18.556646+00:00
-- url     : https://prove2.me/submissions/731cd90e-7016-48ca-9a4d-b0ded50d6999

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a b : Q) : qLe a (qMax a b) := by
  unfold qMax; split
  · assumption
  · exact Int.le_refl _
