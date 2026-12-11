-- Prove2me | Definitions.hex_91.hex_42.Def_LL_SPLIT_block_low_theta_arcs_rough_windowY
-- name    : LL_SPLIT_block_low_theta_arcs_rough_windowY
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:09:41.976689+00:00
-- url     : https://prove2.me/theorems/9142dc06-834a-5202-8f4c-c597d72ce521
-- title:
--   Window length $Y=X^{7/12+\varepsilon/2}$
-- statement:
--   For real $X$ and $\varepsilon$, $Y(X,\varepsilon)=X^{7/12+\varepsilon/2}$, a real power.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs_rough

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def windowY (X ε : ℝ) : ℝ := X ^ (7 / 12 + ε / 2)

end

end LL_SPLIT_block_low_theta_arcs_rough


