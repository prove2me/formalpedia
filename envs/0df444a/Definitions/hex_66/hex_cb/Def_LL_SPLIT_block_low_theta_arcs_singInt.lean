-- Prove2me | Definitions.hex_66.hex_cb.Def_LL_SPLIT_block_low_theta_arcs_singInt
-- name    : LL_SPLIT_block_low_theta_arcs_singInt
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:05:34.924377+00:00
-- url     : https://prove2.me/theorems/66cb19ee-af0b-57f4-8097-187a200d0552
-- title:
--   Singular integral $J(n)$
-- statement:
--   For reals $X,Y,P$ and natural $n$, the sum over the window pairs $(k,m)$ of $n$ of $f_2(Y^{1/4}P^{-2},m)/\log k$.

import Mathlib
import Definitions.hex_71.hex_ca.Def_LL_SPLIT_block_low_theta_arcs_windowPairs
import Definitions.hex_19.hex_c4.Def_LL_SPLIT_block_low_theta_arcs_f2Weight

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def singInt (X Y P : ℝ) (n : ℕ) : ℝ := ∑ v ∈ windowPairs X Y n, (1 / Real.log (v.1 : ℝ)) * f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (v.2 : ℝ)

end

end LL_SPLIT_block_low_theta_arcs


