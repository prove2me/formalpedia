-- Prove2me | Definitions.hex_f3.hex_62.Def_LL_Decomp577d_cutoff
-- name    : LL_Decomp577d_cutoff
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:30:02.950087+00:00
-- url     : https://prove2.me/theorems/f3621aa1-3033-5404-bf78-ad64971f61b8
-- title:
--   The lower cutoff $n\,L(n_1)^{-9}$
-- statement:
--   For natural numbers $n_1,n$, the cutoff is the real number $n\cdot L(n_1)^{-9}$, an integer power, which is $0$ when $L(n_1)=0$.

import Mathlib
import Definitions.hex_85.hex_f3.Def_LL_Decomp577d_logScale
import Definitions.hex_50.hex_7c.Def_LL_Decomp577d_L

namespace LL_Decomp577d

noncomputable section

open Finset Real

noncomputable def cutoff (n₁ n : ℕ) : ℝ := (n : ℝ) * L n₁ ^ (-9 : ℤ)

end

end LL_Decomp577d


