-- Prove2me | Definitions.hex_ad.hex_66.Def_LL_KLMidNum1127_PrintedRow_threshold
-- name    : LL_KLMidNum1127_PrintedRow_threshold
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-27T22:56:20.794352+00:00
-- url     : https://prove2.me/theorems/ad664a3b-6c52-41ec-9df9-ac4f2c60ff0f
-- title:
--   The threshold $x_0$ of a row
-- statement:
--   For a row with log index $k$, $x_0=4\cdot10^{18}$ if $k=0$ and $x_0=e^{k}$ otherwise, as a real number.

import Mathlib
import Definitions.hex_75.hex_44.Def_LL_KLMidNum1127_evenBase
import Definitions.hex_cf.hex_35.Def_LL_KLMidNum1127_PrintedRow

namespace LL_KLMidNum1127

noncomputable section

open Real

noncomputable def PrintedRow.threshold (r : PrintedRow) : ℝ :=
  if r.logIndex = 0 then evenBase else Real.exp r.logIndex

end

end LL_KLMidNum1127


