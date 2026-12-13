-- Prove2me | Definitions.hex_99.hex_d3.Def_LL_KLEndpoint92_tailMass
-- name    : LL_KLEndpoint92_tailMass
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:38:16.032897+00:00
-- url     : https://prove2.me/theorems/99d3b17a-a1ce-534e-98ba-c626026dbaf7
-- title:
--   Endpoint mass $\nu_m(a)$
-- statement:
--   For natural $m$ and real $a$, $\int_0^a w_m+\int_{1-a}^1 w_m$, oriented interval integrals.

import Mathlib
import Definitions.hex_34.hex_ed.Def_LL_KLEndpoint92_weight

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory intervalIntegral

noncomputable def tailMass (m : ℕ) (a : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..a, weight m t) + (∫ t in (1 - a)..1, weight m t)

end

end LL_KLEndpoint92


