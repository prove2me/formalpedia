-- Prove2me | Definitions.hex_81.hex_b1.Def_LL_KLMidNum1127_PrintedRow_uQ
-- name    : LL_KLMidNum1127_PrintedRow_uQ
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-28T07:03:13.014719+00:00
-- url     : https://prove2.me/theorems/81b16057-abdd-4c4c-aafc-df0e4e272c52
-- title:
--   The parameter $u=\delta/m$ of a row
-- statement:
--   The exact rational $u=\delta/m$ of a row.

import Mathlib
import Definitions.hex_cf.hex_35.Def_LL_KLMidNum1127_PrintedRow
import Definitions.hex_97.hex_1c.Def_LL_KLMidNum1127_PrintedRow_deltaQ

namespace LL_KLMidNum1127

noncomputable section

open Real Set

def PrintedRow.uQ (r : PrintedRow) : ℚ := r.deltaQ / r.m

end

end LL_KLMidNum1127


