-- Prove2me | Definitions.hex_d0.hex_93.Def_LL_SemiprimeEnergy628_z0
-- name    : LL_SemiprimeEnergy628_z0
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:02:04.520184+00:00
-- url     : https://prove2.me/theorems/d093b585-c901-5ecb-bcdc-5acb574dfb3b
-- title:
--   Sieve level $z_0=Y^{1/4}L^{-2B}$
-- statement:
--   For reals $X,B,\varepsilon$, $z_0=Y^{1/4}\big((\log X)^B\big)^{-2}$ with $Y=X^{7/12+\varepsilon/2}$.

import Mathlib
import Definitions.hex_79.hex_3c.Def_LL_SemiprimeEnergy628_Y

namespace LL_SemiprimeEnergy628

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def z0 (X B ε : ℝ) : ℝ := Y X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)

end

end LL_SemiprimeEnergy628


