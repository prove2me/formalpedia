-- Prove2me | Definitions.hex_a3.hex_ec.Def_LL_KLEndpoint92_PrintedRow_aQ
-- name    : LL_KLEndpoint92_PrintedRow_aQ
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:37:54.145292+00:00
-- url     : https://prove2.me/theorems/a3ec3482-228c-5832-90af-3421fab5d26a
-- title:
--   The parameter $a$ of a row
-- statement:
--   The rational number $a=k/10^4$ where $k$ is the row's stored $a$ units.

import Mathlib
import Definitions.hex_0b.hex_60.Def_LL_KLEndpoint92_PrintedRow

namespace LL_KLEndpoint92

noncomputable section

open Real Set

def PrintedRow.aQ (r : PrintedRow) : ℚ := r.aUnits / 10000

end

end LL_KLEndpoint92


