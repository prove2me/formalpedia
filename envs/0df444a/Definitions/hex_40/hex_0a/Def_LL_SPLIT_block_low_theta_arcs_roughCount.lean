-- Prove2me | Definitions.hex_40.hex_0a.Def_LL_SPLIT_block_low_theta_arcs_roughCount
-- name    : LL_SPLIT_block_low_theta_arcs_roughCount
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:05:01.90769+00:00
-- url     : https://prove2.me/theorems/400a4603-e9ab-5818-864d-03601bb7d053
-- title:
--   Rough representation count $r(n)$
-- statement:
--   The number of pairs $(k,m)$ in the window pairs of $n$ with $k$ prime and every prime factor of $m$ at least $Y^{1/4}P^{-2}$.

import Mathlib
import Definitions.hex_71.hex_ca.Def_LL_SPLIT_block_low_theta_arcs_windowPairs

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def roughCount (X Y P : ℝ) (n : ℕ) : ℕ := ((windowPairs X Y n).filter (fun v => v.1.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ v.2 → Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))).card

end

end LL_SPLIT_block_low_theta_arcs


