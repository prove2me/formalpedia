-- Prove2me | Definitions.hex_73.hex_7e.Def_LL_KLEndpoint92_tailCoefficient
-- name    : LL_KLEndpoint92_tailCoefficient
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:38:26.205359+00:00
-- url     : https://prove2.me/theorems/737ef210-190f-5f8e-b166-7dfdb9cff5c9
-- title:
--   Brun Titchmarsh coefficient $\tau(\delta,u,X)$
-- statement:
--   $2(1+\delta)(e^u-1)\cdot\frac{\log(e^uX(1+\delta))}{\log(X(e^u-1))}\cdot X$, with Lean's real logarithm and division.

import Mathlib

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory

noncomputable def tailCoefficient (δ u X : ℝ) : ℝ :=
  2 * (1 + δ) * (Real.exp u - 1) *
    (Real.log (Real.exp u * X * (1 + δ)) / Real.log (X * (Real.exp u - 1))) * X

end

end LL_KLEndpoint92


