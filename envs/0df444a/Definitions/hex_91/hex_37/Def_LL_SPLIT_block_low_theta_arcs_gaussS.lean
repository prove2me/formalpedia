-- Prove2me | Definitions.hex_91.hex_37.Def_LL_SPLIT_block_low_theta_arcs_gaussS
-- name    : LL_SPLIT_block_low_theta_arcs_gaussS
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:03:23.429928+00:00
-- url     : https://prove2.me/theorems/9137d7ce-09af-5f3e-8731-e3ce3f09f94e
-- title:
--   Quadratic Gauss sum over reduced residues
-- statement:
--   For natural $q,a$, $S(q,a)=\sum e(ax^2/q)$ over $0\le x<q$ with $\gcd(x,q)=1$.

import Mathlib
import Definitions.hex_e2.hex_65.Def_LL_SPLIT_block_low_theta_arcs_ee

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex

noncomputable def gaussS (q a : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q), ee ((a * x ^ 2 : ℕ) / (q : ℝ))

end

end LL_SPLIT_block_low_theta_arcs


