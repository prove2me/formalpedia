-- Prove2me | Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
-- name    : BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:55:54.180005+00:00
-- url     : https://prove2.me/theorems/209c3e33-a5c0-4ced-bf0a-4a1aca52d691
-- title:
--   BrownianMotion definitions: ENNReal
-- statement:
--   This module preserves the definitions and supporting declarations in the ENNReal development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L54-L55

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

namespace ENNReal

end ENNReal

@[gcongr]
alias ⟨_, ENat.toENNReal_le'⟩ := ENat.toENNReal_le


