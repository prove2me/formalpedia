-- Prove2me | Definitions.hex_af.hex_a4.Def_LL_Burst9MatrixR3_sigma
-- name    : LL_Burst9MatrixR3_sigma
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-21T04:44:59.40196+00:00
-- url     : https://prove2.me/theorems/afa4455a-9827-417a-b215-25b19952f03d
-- title:
--   Wu's logarithmic integral $\sigma(a,b,c)$
-- statement:
--   $\sigma(a,b,c)$ is the oriented interval integral $\int_a^b \log\frac{c}{t-1}\,\frac{dt}{t}$, so it changes sign when $a>b$, and as a Bochner integral it is 0 if the integrand is not integrable. Real log and division follow the conventions $\log 0=0$, $\log x=\log|x|$ for $x<0$ and $x/0=0$.

import Mathlib

namespace LL_Burst9MatrixR3

noncomputable section

open Real Finset Set MeasureTheory intervalIntegral

def sigma (a b c : ℝ) : ℝ := ∫ t in a..b, log (c / (t - 1)) / t

end

end LL_Burst9MatrixR3


