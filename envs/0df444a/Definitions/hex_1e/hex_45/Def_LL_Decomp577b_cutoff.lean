-- Prove2me | Definitions.hex_1e.hex_45.Def_LL_Decomp577b_cutoff
-- name    : LL_Decomp577b_cutoff
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:35:57.654955+00:00
-- url     : https://prove2.me/theorems/1e45bbc2-2cdf-5026-bdd0-5f61df8148d5
-- title:
--   The lower cutoff $n\,L(n_1)^{-9}$
-- statement:
--   For natural numbers $n_1,n$, the real number $n\cdot L(n_1)^{-9}$, an integer power, which is $0$ when $L(n_1)=0$.

import Mathlib
import Definitions.hex_a2.hex_09.Def_LL_Decomp577b_logScale
import Definitions.hex_ff.hex_7c.Def_LL_Decomp577b_L

namespace LL_Decomp577b

noncomputable section

open Finset Real

noncomputable def cutoff (n₁ n : ℕ) : ℝ := (n : ℝ) * L n₁ ^ (-9 : ℤ)

end

end LL_Decomp577b


