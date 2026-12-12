-- Prove2me | solution 2 for RleRelaxationV3.qLe_max_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:56:29.913801+00:00
-- url     : https://prove2.me/submissions/01779efe-b31a-42f4-ad24-6e8928a722b7

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a b : Q) : qLe b (qMax a b) := by
  unfold qMax; split
  · exact Int.le_refl _
  · rename_i h; dsimp only [qLe] at *; omega
