-- Prove2me | Definitions.hex_68.hex_ca.Def_LL_SemiprimeEnergy628_windowY
-- name    : LL_SemiprimeEnergy628_windowY
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:03:03.859294+00:00
-- url     : https://prove2.me/theorems/68cadb70-bd22-5a2c-82e5-aa371e3c36f9
-- title:
--   Window length $Y=X^{7/12+\varepsilon/2}$, second copy
-- statement:
--   For real $X$ and $\varepsilon$, $X^{7/12+\varepsilon/2}$; the same value as $Y$ under another name.

import Mathlib

namespace LL_SemiprimeEnergy628

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def windowY (X ε : ℝ) : ℝ := X ^ (7 / 12 + ε / 2)

end

end LL_SemiprimeEnergy628


