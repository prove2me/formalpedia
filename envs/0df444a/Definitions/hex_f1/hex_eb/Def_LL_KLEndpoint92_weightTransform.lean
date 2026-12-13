-- Prove2me | Definitions.hex_f1.hex_eb.Def_LL_KLEndpoint92_weightTransform
-- name    : LL_KLEndpoint92_weightTransform
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:36:58.022206+00:00
-- url     : https://prove2.me/theorems/f1ebf3c1-46d5-57fe-8935-df110e1b348c
-- title:
--   Normalized Mellin type transform of the weight
-- statement:
--   For natural $m$, real $\delta$ and complex $s$, $\int_0^1(1+\delta t)^s w_m(t)\,dt$ divided by $\int_0^1 w_m(t)\,dt$, with the complex power $(1+\delta t)^s$.

import Mathlib
import Definitions.hex_34.hex_ed.Def_LL_KLEndpoint92_weight

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory

noncomputable def weightTransform (m : ℕ) (δ : ℝ) (s : ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..1, ((1 + δ * t : ℝ) : ℂ) ^ s * (weight m t : ℂ)) /
    ((∫ t in (0 : ℝ)..1, weight m t : ℝ) : ℂ)

end

end LL_KLEndpoint92


