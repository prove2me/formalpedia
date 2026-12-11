-- Prove2me | Definitions.hex_23.hex_4c.Def_LL_SPLIT_block_low_theta_arcs_rough_roughShortSum
-- name    : LL_SPLIT_block_low_theta_arcs_rough_roughShortSum
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:10:36.627049+00:00
-- url     : https://prove2.me/theorems/234c4878-6ac8-5aa4-9194-090d6945e1e4
-- title:
--   Short exponential sum over squares of rough numbers
-- statement:
--   For reals $Y,P,H,\alpha,t$, the sum of $e(\alpha m^2)$ over $m$ with $\sqrt Y/2\le m<\sqrt Y$, $t<m^2\le t+H$, and every prime factor of $m$ at least $Y^{1/4}P^{-2}$.

import Mathlib
import Definitions.hex_68.hex_f2.Def_LL_SPLIT_block_low_theta_arcs_rough_squareWindow
import Definitions.hex_cc.hex_9c.Def_LL_SPLIT_block_low_theta_arcs_rough_roughWeight

namespace LL_SPLIT_block_low_theta_arcs_rough

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def roughShortSum (Y P H α t : ℝ) : ℂ :=
  ∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
    roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))

end

end LL_SPLIT_block_low_theta_arcs_rough


