-- Prove2me | solution 1 for Immanant2QuotientRG.weight2_hook_difference_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:13:02.492038+00:00
-- url     : https://prove2.me/submissions/bd80469e-b1c2-4270-b6c9-59562f3998dc

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (s : Int) :
    (2 * s + 3) - (2 * s - 1) = 4 := by
  omega
