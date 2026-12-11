-- Prove2me | solution 1 for HeisenbergSU3Chasms.rat_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:59:59.436988+00:00
-- url     : https://prove2.me/submissions/8489057d-51cd-4460-a44e-a3c8f57fff77

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (x : Rat) : 0 ≤ x * x := mul_self_nonneg x
