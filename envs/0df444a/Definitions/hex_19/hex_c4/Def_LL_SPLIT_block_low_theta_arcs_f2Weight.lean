-- Prove2me | Definitions.hex_19.hex_c4.Def_LL_SPLIT_block_low_theta_arcs_f2Weight
-- name    : LL_SPLIT_block_low_theta_arcs_f2Weight
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:05:12.618099+00:00
-- url     : https://prove2.me/theorems/19c44869-79b7-51b6-bca1-44ae535e5f6e
-- title:
--   Buchstab type weight $f_2$
-- statement:
--   For reals $z_0,u$, $f_2(z_0,u)=1/\log u+\int_{z_0}^{\sqrt u}\frac{dt}{t\log t\log(u/t)}$, an oriented interval integral.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def f2Weight (z0 u : ℝ) : ℝ := 1 / Real.log u + ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t))

end

end LL_SPLIT_block_low_theta_arcs


