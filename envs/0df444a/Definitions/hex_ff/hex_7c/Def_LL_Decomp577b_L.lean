-- Prove2me | Definitions.hex_ff.hex_7c.Def_LL_Decomp577b_L
-- name    : LL_Decomp577b_L
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:35:32.4459+00:00
-- url     : https://prove2.me/theorems/ff7c3b7a-f305-579c-99e8-7b21cb9a665f
-- title:
--   The scale $L(n_1)$
-- statement:
--   For a natural number $n_1$, $L(n_1)=\mathrm{logScale}(n_1)$.

import Mathlib
import Definitions.hex_a2.hex_09.Def_LL_Decomp577b_logScale

namespace LL_Decomp577b

noncomputable section

open Finset Real

noncomputable def L (n₁ : ℕ) : ℝ := Decomp115.logScale n₁

end

end LL_Decomp577b


