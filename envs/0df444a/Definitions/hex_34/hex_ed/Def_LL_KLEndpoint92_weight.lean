-- Prove2me | Definitions.hex_34.hex_ed.Def_LL_KLEndpoint92_weight
-- name    : LL_KLEndpoint92_weight
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:36:35.389697+00:00
-- url     : https://prove2.me/theorems/34ed0906-3bac-5c41-b90d-6f44fecaa3fb
-- title:
--   Polynomial weight $w_m(t)=(4t(1-t))^m$
-- statement:
--   For natural $m$ and real $t$, $(4t(1-t))^m$.

import Mathlib

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory intervalIntegral

def weight (m : ℕ) (t : ℝ) : ℝ := (4 * t * (1 - t)) ^ m

end

end LL_KLEndpoint92


