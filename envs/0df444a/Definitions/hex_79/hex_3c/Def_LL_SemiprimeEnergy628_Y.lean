-- Prove2me | Definitions.hex_79.hex_3c.Def_LL_SemiprimeEnergy628_Y
-- name    : LL_SemiprimeEnergy628_Y
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:01:43.198916+00:00
-- url     : https://prove2.me/theorems/793c5553-2b13-5d81-90b4-0e7626e772ee
-- title:
--   Window length $Y=X^{7/12+\varepsilon/2}$
-- statement:
--   For real $X$ and $\varepsilon$, $Y(X,\varepsilon)=X^{7/12+\varepsilon/2}$, a real power.

import Mathlib

namespace LL_SemiprimeEnergy628

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def Y (X ε : ℝ) : ℝ := X ^ (7 / 12 + ε / 2)

end

end LL_SemiprimeEnergy628


