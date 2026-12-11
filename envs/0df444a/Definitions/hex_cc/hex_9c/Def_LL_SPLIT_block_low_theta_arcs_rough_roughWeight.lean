-- Prove2me | Definitions.hex_cc.hex_9c.Def_LL_SPLIT_block_low_theta_arcs_rough_roughWeight
-- name    : LL_SPLIT_block_low_theta_arcs_rough_roughWeight
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:10:13.651435+00:00
-- url     : https://prove2.me/theorems/cc9c141f-44a6-525e-82e9-d41e56a6f5b0
-- title:
--   Indicator of $z$ rough integers
-- statement:
--   For real $z$ and natural $m$, the value is $1$ if every prime divisor $p$ of $m$ satisfies $p\ge z$, and $0$ otherwise; in particular it is $1$ at $m=1$ and $0$ at $m=0$ when $z>2$.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs_rough

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def roughWeight (z : ℝ) (m : ℕ) : ℂ :=
  if ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ) then 1 else 0

end

end LL_SPLIT_block_low_theta_arcs_rough


