-- Prove2me | Definitions.hex_92.hex_32.Def_LL_KLMidNum1127_rowEndpointX
-- name    : LL_KLMidNum1127_rowEndpointX
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-28T11:20:46.844922+00:00
-- url     : https://prove2.me/theorems/92329f7d-9372-49c0-8f25-cc047c0e271a
-- title:
--   The least admissible point $X$ of a row
-- statement:
--   For a row, $X=x_0/\bigl(e^{u}(1+\delta)\bigr)$, with $x_0$, $u$ and $\delta$ as above.

import Mathlib
import Definitions.hex_cf.hex_35.Def_LL_KLMidNum1127_PrintedRow
import Definitions.hex_ad.hex_66.Def_LL_KLMidNum1127_PrintedRow_threshold
import Definitions.hex_97.hex_1c.Def_LL_KLMidNum1127_PrintedRow_deltaQ
import Definitions.hex_81.hex_b1.Def_LL_KLMidNum1127_PrintedRow_uQ

namespace LL_KLMidNum1127

noncomputable section

open Real Set MeasureTheory

noncomputable def rowEndpointX (r : PrintedRow) : ℝ :=
  r.threshold / (Real.exp r.uQ * (1 + (r.deltaQ : ℝ)))

end

end LL_KLMidNum1127


