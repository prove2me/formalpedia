-- Prove2me | Definitions.hex_75.hex_fb.Def_LL_KLEndpoint92_PrintedRow_deltaQ
-- name    : LL_KLEndpoint92_PrintedRow_deltaQ
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:35:29.50313+00:00
-- url     : https://prove2.me/theorems/75fbd180-63cd-53d0-b43e-6ca77cb3b4c9
-- title:
--   The parameter $\delta$ of a row
-- statement:
--   The rational number $\delta=d/10^{12}$ where $d$ is the row's stored delta units.

import Mathlib
import Definitions.hex_0b.hex_60.Def_LL_KLEndpoint92_PrintedRow

namespace LL_KLEndpoint92

noncomputable section

open Real Set

def PrintedRow.deltaQ (r : PrintedRow) : ℚ := r.deltaUnits / 10 ^ 12

end

end LL_KLEndpoint92


