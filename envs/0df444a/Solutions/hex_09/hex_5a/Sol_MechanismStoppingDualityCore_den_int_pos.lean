-- Prove2me | solution 1 for MechanismStoppingDualityCore.den_int_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:03:32.091891+00:00
-- url     : https://prove2.me/submissions/78690bf8-b755-48f5-a707-05fafbbdc988

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos
  omega
