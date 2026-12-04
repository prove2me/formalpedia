-- Prove2me | Definitions.hex_50.hex_7c.Def_LL_Decomp577d_L
-- name    : LL_Decomp577d_L
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:29:37.178192+00:00
-- url     : https://prove2.me/theorems/507cda0e-5128-5d5a-95a7-def05fc78151
-- title:
--   The scale $L(n_1)$
-- statement:
--   For a natural number $n_1$, $L(n_1)=\mathrm{logScale}(n_1)=\log\bigl(n_1/\log n_1\bigr)/\log 2$.

import Mathlib
import Definitions.hex_85.hex_f3.Def_LL_Decomp577d_logScale

namespace LL_Decomp577d

noncomputable section

open Finset Real

noncomputable def L (n₁ : ℕ) : ℝ := Decomp115.logScale n₁

end

end LL_Decomp577d


