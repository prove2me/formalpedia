-- Prove2me | Definitions.hex_85.hex_f3.Def_LL_Decomp577d_logScale
-- name    : LL_Decomp577d_logScale
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:29:14.781661+00:00
-- url     : https://prove2.me/theorems/85f321ed-0395-5681-a28c-854d5309dd5c
-- title:
--   The logarithmic scale $\log(n/\log n)/\log 2$
-- statement:
--   For a natural number $n$, $\mathrm{logScale}(n)=\log\bigl(n/\log n\bigr)/\log 2$, with Lean's real logarithm, so $\log 0=0$ and division by zero gives $0$.

import Mathlib

namespace LL_Decomp577d.Decomp115

noncomputable section

open Finset Real

noncomputable def logScale (n : ℕ) : ℝ := Real.log (n / Real.log n) / Real.log 2

end

end LL_Decomp577d.Decomp115


