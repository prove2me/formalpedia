-- Prove2me | Definitions.hex_d6.hex_df.Def_LL_KLEndpoint92_rowEndpointX
-- name    : LL_KLEndpoint92_rowEndpointX
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:36:25.745601+00:00
-- url     : https://prove2.me/theorems/d6df8203-b1fe-5cd4-a0a5-d29c3179614d
-- title:
--   Least admissible $X$ of a row
-- statement:
--   $X=T/(e^{u}(1+\delta))$ with $T$ the threshold of the row.

import Mathlib
import Definitions.hex_0b.hex_60.Def_LL_KLEndpoint92_PrintedRow
import Definitions.hex_d0.hex_cf.Def_LL_KLEndpoint92_PrintedRow_threshold
import Definitions.hex_75.hex_fb.Def_LL_KLEndpoint92_PrintedRow_deltaQ
import Definitions.hex_7b.hex_35.Def_LL_KLEndpoint92_PrintedRow_uQ

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory

noncomputable def rowEndpointX (r : PrintedRow) : ℝ :=
  r.threshold / (Real.exp r.uQ * (1 + (r.deltaQ : ℝ)))

end

end LL_KLEndpoint92


