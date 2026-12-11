-- Prove2me | Definitions.hex_6e.hex_b4.Def_LL_SPLIT_block_low_theta_arcs_series2
-- name    : LL_SPLIT_block_low_theta_arcs_series2
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:04:39.101991+00:00
-- url     : https://prove2.me/theorems/6eb4f580-e54d-5e7c-af17-1eb2e6818e7b
-- title:
--   Truncated singular series $\mathfrak S(n,P)$
-- statement:
--   For natural $n$ and real $P$, the sum of $A(n,q)$ over $1\le q\le\lfloor P\rfloor$.

import Mathlib
import Definitions.hex_cb.hex_d2.Def_LL_SPLIT_block_low_theta_arcs_A2

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def series2 (n : ℕ) (P : ℝ) : ℂ := ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, A2 n q

end

end LL_SPLIT_block_low_theta_arcs


