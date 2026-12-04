-- Prove2me | Definitions.hex_a2.hex_09.Def_LL_Decomp577b_logScale
-- name    : LL_Decomp577b_logScale
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:35:15.726297+00:00
-- url     : https://prove2.me/theorems/a20955ae-fee0-57fa-8f9e-ffc54b7f7c07
-- title:
--   The logarithmic scale $\log(n/\log n)/\log 2$
-- statement:
--   For a natural number $n$, $\mathrm{logScale}(n)=\log\bigl(n/\log n\bigr)/\log 2$, with Lean's real logarithm, so $\log 0=0$ and division by zero gives $0$.

import Mathlib

namespace LL_Decomp577b.Decomp115

noncomputable section

open Finset Real

noncomputable def logScale (n : ℕ) : ℝ := Real.log (n / Real.log n) / Real.log 2

end

end LL_Decomp577b.Decomp115


