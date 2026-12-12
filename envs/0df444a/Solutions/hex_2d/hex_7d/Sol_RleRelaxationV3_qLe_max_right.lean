-- Prove2me | solution 1 for RleRelaxationV3.qLe_max_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:54:55.191413+00:00
-- url     : https://prove2.me/submissions/6e23aaab-c21d-47c4-a89a-997613ac053c

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a b : Q) : qLe b (qMax a b) := by
  unfold qMax
  split
  · exact Int.le_refl _
  · rename_i h
    simp only [qLe] at *
    omega
