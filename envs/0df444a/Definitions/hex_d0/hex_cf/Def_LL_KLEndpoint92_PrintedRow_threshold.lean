-- Prove2me | Definitions.hex_d0.hex_cf.Def_LL_KLEndpoint92_PrintedRow_threshold
-- name    : LL_KLEndpoint92_PrintedRow_threshold
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T11:47:30.621509+00:00
-- url     : https://prove2.me/theorems/d0cf6ccd-1fac-5fac-8ebd-f11d14fdb002
-- title:
--   Threshold of a row
-- statement:
--   $4\cdot10^{18}$ if the row's log index is $0$, and $e^{k}$ for log index $k$ otherwise, as a real number.

import Mathlib
import Definitions.hex_0b.hex_60.Def_LL_KLEndpoint92_PrintedRow
import Definitions.hex_28.hex_e5.Def_LL_KLEndpoint92_evenBase

namespace LL_KLEndpoint92

noncomputable section

open Real

noncomputable def PrintedRow.threshold (r : PrintedRow) : ℝ :=
  if r.logIndex = 0 then evenBase else Real.exp r.logIndex

end

end LL_KLEndpoint92


