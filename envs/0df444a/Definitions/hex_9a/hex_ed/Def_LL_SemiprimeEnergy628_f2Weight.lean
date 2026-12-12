-- Prove2me | Definitions.hex_9a.hex_ed.Def_LL_SemiprimeEnergy628_f2Weight
-- name    : LL_SemiprimeEnergy628_f2Weight
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:03:13.945065+00:00
-- url     : https://prove2.me/theorems/9aed5374-6579-5406-af75-b7a001e708b6
-- title:
--   Buchstab type weight $f_2$
-- statement:
--   For reals $z_0,u$, $f_2(z_0,u)=1/\log u+\int_{z_0}^{\sqrt u}\frac{dt}{t\log t\log(u/t)}$, an oriented interval integral.

import Mathlib

namespace LL_SemiprimeEnergy628

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def f2Weight (z0 u : ℝ) : ℝ := 1 / Real.log u + ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t))

end

end LL_SemiprimeEnergy628


