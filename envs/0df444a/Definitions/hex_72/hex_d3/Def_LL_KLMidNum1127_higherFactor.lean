-- Prove2me | Definitions.hex_72.hex_d3.Def_LL_KLMidNum1127_higherFactor
-- name    : LL_KLMidNum1127_higherFactor
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-28T11:36:38.873482+00:00
-- url     : https://prove2.me/theorems/72d38a9d-9bda-457c-9053-e36f7c711d43
-- title:
--   The normalized $m$-th derivative factor $F_{m,\delta}$
-- statement:
--   For $m\in\mathbb N$ and real $\delta$, $F_{m,\delta}=\int_0^1(1+\delta t)^{m+1}|w_m^{(m)}(t)|\,dt\big/\int_0^1 w_m(t)\,dt$, where $w_m^{(m)}$ is the $m$-th derivative of $w_m$.

import Mathlib
import Definitions.hex_96.hex_c6.Def_LL_KLMidNum1127_weight

namespace LL_KLMidNum1127

noncomputable section

open Real Set MeasureTheory intervalIntegral

noncomputable def higherFactor (m : ℕ) (δ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) * |iteratedDeriv m (weight m) t|) /
    (∫ t in (0 : ℝ)..1, weight m t)

end

end LL_KLMidNum1127


