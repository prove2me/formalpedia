-- Prove2me | solution 1 for OV96.pascal_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:16:02.727426+00:00
-- url     : https://prove2.me/submissions/0010e1b0-8582-4452-9e79-787cc36d7d72

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := by
  rfl
