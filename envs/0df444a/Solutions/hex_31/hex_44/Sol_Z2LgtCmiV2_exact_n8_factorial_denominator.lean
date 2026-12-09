-- Prove2me | solution 1 for Z2LgtCmiV2.exact_n8_factorial_denominator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:10:30.696276+00:00
-- url     : https://prove2.me/submissions/d3b99783-0ed2-4759-b5bb-0f3c82e0de45

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution :
    factNat 8 = 40320 ∧ factNat 8 > 10000 := by
  decide
