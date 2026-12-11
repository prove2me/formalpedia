-- Prove2me | Definitions.hex_8a.hex_ab.Def_LL_SPLIT_block_low_theta_arcs_majorError
-- name    : LL_SPLIT_block_low_theta_arcs_majorError
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:07:17.886266+00:00
-- url     : https://prove2.me/theorems/8aabc52c-2527-57f2-a1d8-d532f3dfbab9
-- title:
--   Major arc error at $n$
-- statement:
--   $r(n)$ minus the minor arc Fourier coefficient minus $\mathfrak S(n,P)J(n)$, as a complex number.

import Mathlib
import Definitions.hex_6e.hex_b4.Def_LL_SPLIT_block_low_theta_arcs_series2
import Definitions.hex_40.hex_0a.Def_LL_SPLIT_block_low_theta_arcs_roughCount
import Definitions.hex_66.hex_cb.Def_LL_SPLIT_block_low_theta_arcs_singInt
import Definitions.hex_9c.hex_8d.Def_LL_SPLIT_block_low_theta_arcs_minorCoefficient

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def majorError (X Y H P : ℝ) (n : ℕ) : ℂ :=
  (roughCount X Y P n : ℂ) - minorCoefficient X Y H P n -
    series2 n P * (singInt X Y P n : ℂ)

end

end LL_SPLIT_block_low_theta_arcs


