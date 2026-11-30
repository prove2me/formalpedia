-- Prove2me | Definitions.hex_97.hex_1c.Def_LL_KLMidNum1127_PrintedRow_deltaQ
-- name    : LL_KLMidNum1127_PrintedRow_deltaQ
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-27T23:10:22.322798+00:00
-- url     : https://prove2.me/theorems/971cc844-c804-4d6d-933d-a754db57fcf1
-- title:
--   The step $\delta$ of a row
-- statement:
--   The exact rational $\delta$ of a row, its stored integer divided by $10^{12}$.

import Mathlib
import Definitions.hex_cf.hex_35.Def_LL_KLMidNum1127_PrintedRow

namespace LL_KLMidNum1127

noncomputable section

open Real Set

def PrintedRow.deltaQ (r : PrintedRow) : ℚ := r.deltaUnits / 10 ^ 12

end

end LL_KLMidNum1127


