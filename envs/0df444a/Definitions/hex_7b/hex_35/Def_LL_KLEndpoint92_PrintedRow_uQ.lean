-- Prove2me | Definitions.hex_7b.hex_35.Def_LL_KLEndpoint92_PrintedRow_uQ
-- name    : LL_KLEndpoint92_PrintedRow_uQ
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:35:54.504657+00:00
-- url     : https://prove2.me/theorems/7b350d59-07ab-5b6f-9af0-b125e8a82b8a
-- title:
--   The parameter $u=\delta/m$ of a row
-- statement:
--   The rational number $\delta/m$; it is $0$ when $m=0$.

import Mathlib
import Definitions.hex_0b.hex_60.Def_LL_KLEndpoint92_PrintedRow
import Definitions.hex_75.hex_fb.Def_LL_KLEndpoint92_PrintedRow_deltaQ

namespace LL_KLEndpoint92

noncomputable section

open Real Set

def PrintedRow.uQ (r : PrintedRow) : ℚ := r.deltaQ / r.m

end

end LL_KLEndpoint92


