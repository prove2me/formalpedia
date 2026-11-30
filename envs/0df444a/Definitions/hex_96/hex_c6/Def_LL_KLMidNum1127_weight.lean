-- Prove2me | Definitions.hex_96.hex_c6.Def_LL_KLMidNum1127_weight
-- name    : LL_KLMidNum1127_weight
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-28T11:31:36.798976+00:00
-- url     : https://prove2.me/theorems/96c6e9c0-f190-52ae-840f-e512ccd8e3cb
-- title:
--   The polynomial weight $w_m(t)=(4t(1-t))^m$
-- statement:
--   For a natural number $m$ and real $t$, $w_m(t)=(4t(1-t))^m$.

import Mathlib

namespace LL_KLMidNum1127

noncomputable section

open Real Set MeasureTheory intervalIntegral

def weight (m : ℕ) (t : ℝ) : ℝ := (4 * t * (1 - t)) ^ m

end

end LL_KLMidNum1127


