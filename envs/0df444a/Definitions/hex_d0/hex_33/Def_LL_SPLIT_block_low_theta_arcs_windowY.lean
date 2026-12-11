-- Prove2me | Definitions.hex_d0.hex_33.Def_LL_SPLIT_block_low_theta_arcs_windowY
-- name    : LL_SPLIT_block_low_theta_arcs_windowY
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:03:58.141713+00:00
-- url     : https://prove2.me/theorems/d0338d7b-dfbb-5f7d-981b-71fef03d7383
-- title:
--   Window length $Y=X^{7/12+\varepsilon/2}$
-- statement:
--   For real $X$ and $\varepsilon$, $Y(X,\varepsilon)=X^{7/12+\varepsilon/2}$, a real power.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def windowY (X ε : ℝ) : ℝ := X ^ (7 / 12 + ε / 2)

end

end LL_SPLIT_block_low_theta_arcs


