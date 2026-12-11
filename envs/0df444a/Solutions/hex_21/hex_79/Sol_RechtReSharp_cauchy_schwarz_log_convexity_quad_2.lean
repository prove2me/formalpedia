-- Prove2me | solution 2 for RechtReSharp.cauchy_schwarz_log_convexity_quad
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:44:26.372277+00:00
-- url     : https://prove2.me/submissions/82aaea66-06d4-468a-a6d4-0d773b35bd91

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution
    (Hk Hkm1 Hkm2 S1 S2 alpha D : Int)
    (hcs : Hkm1 * Hkm1 <= Hk * Hkm2)
    (ha : 0 <= alpha) (hS2 : 0 <= S2)
    (hquad : 0 <= D * Hk * Hk - D * S1 * Hk * Hkm1 + alpha * S2 * Hkm1 * Hkm1) :
    0 <= D * Hk * Hk - D * S1 * Hk * Hkm1 + alpha * S2 * Hk * Hkm2 := by
  have haS2 : 0 <= alpha * S2 := Int.mul_nonneg ha hS2
  have hdiff : 0 <= (alpha * S2) * (Hk * Hkm2 - Hkm1 * Hkm1) :=
    Int.mul_nonneg haS2 (by omega)
  have hrel : (D * Hk * Hk - D * S1 * Hk * Hkm1 + alpha * S2 * Hk * Hkm2) -
      (D * Hk * Hk - D * S1 * Hk * Hkm1 + alpha * S2 * Hkm1 * Hkm1) =
      (alpha * S2) * (Hk * Hkm2 - Hkm1 * Hkm1) := by grind
  omega
