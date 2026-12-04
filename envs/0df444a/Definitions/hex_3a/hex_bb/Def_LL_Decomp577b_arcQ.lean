-- Prove2me | Definitions.hex_3a.hex_bb.Def_LL_Decomp577b_arcQ
-- name    : LL_Decomp577b_arcQ
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:37:14.130191+00:00
-- url     : https://prove2.me/theorems/3abbbd90-8197-5610-80ed-66ceb68d4663
-- title:
--   The arc parameter $Q=n\,L(n_1)^{-10}/P$
-- statement:
--   For natural numbers $n_1,n$, $Q(n_1,n)=n\,L(n_1)^{-10}/P(n)$, with division by zero giving $0$.

import Mathlib
import Definitions.hex_a2.hex_09.Def_LL_Decomp577b_logScale
import Definitions.hex_ff.hex_7c.Def_LL_Decomp577b_L
import Definitions.hex_9e.hex_ba.Def_LL_Decomp577b_arcP

namespace LL_Decomp577b

noncomputable section

open Finset Real

noncomputable def arcQ (n₁ n : ℕ) : ℝ := (n : ℝ) * L n₁ ^ (-10 : ℤ) / arcP n

end

end LL_Decomp577b


