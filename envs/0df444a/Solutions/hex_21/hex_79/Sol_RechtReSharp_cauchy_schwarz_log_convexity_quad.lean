-- Prove2me | solution 1 for RechtReSharp.cauchy_schwarz_log_convexity_quad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:42:32.995261+00:00
-- url     : https://prove2.me/submissions/1aabfbea-e74b-477f-b9a4-62e19c112c9c

import Mathlib
import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (Hk Hkm1 Hkm2 S1 S2 alpha D : Int)
    (hcs : Hkm1 * Hkm1 <= Hk * Hkm2)
    (ha : 0 <= alpha) (hS2 : 0 <= S2)
    (hquad : 0 <= D * Hk * Hk - D * S1 * Hk * Hkm1 + alpha * S2 * Hkm1 * Hkm1) :
    0 <= D * Hk * Hk - D * S1 * Hk * Hkm1 + alpha * S2 * Hk * Hkm2 := by
  have := mul_nonneg (mul_nonneg ha hS2) (sub_nonneg.2 hcs)
  nlinarith [this]
