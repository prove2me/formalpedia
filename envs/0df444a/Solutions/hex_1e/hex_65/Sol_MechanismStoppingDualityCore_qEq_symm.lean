-- Prove2me | solution 1 for MechanismStoppingDualityCore.qEq_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:04:33.520907+00:00
-- url     : https://prove2.me/submissions/18532383-3b9b-4686-86d5-206a92a6f920

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution {a b : RatQ} (h : qEq a b) : qEq b a := h.symm
