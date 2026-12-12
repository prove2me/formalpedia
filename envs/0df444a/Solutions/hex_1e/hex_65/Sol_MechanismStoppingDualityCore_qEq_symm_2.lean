-- Prove2me | solution 2 for MechanismStoppingDualityCore.qEq_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:04:40.070491+00:00
-- url     : https://prove2.me/submissions/30c072b5-7566-40c9-9eba-5bcf3def1195

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution {a b : RatQ} (h : qEq a b) : qEq b a := by
  unfold qEq at *; exact h.symm
