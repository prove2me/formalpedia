-- Prove2me | solution 1 for Immanant2QuotientRG.puiseux_3cycle_constants_w3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:14:54.471947+00:00
-- url     : https://prove2.me/submissions/7316de0e-5abc-4b29-8d4c-2ae3b423e303

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution :
    (8 * (1 : Int) + (-3) = 5) ∧
    (4 * (-1 : Int) + 0 = -4) ∧
    (4 * (-1 : Int) + 0 ≠ 0) ∧
    (8 * (1 : Int) + 3 = 11) := by
  decide
