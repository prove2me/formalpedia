-- Prove2me | solution 1 for FunctionalBatchCodes.T15_projective_simplex_s2_exact_capacity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:15:57.2606+00:00
-- url     : https://prove2.me/submissions/bd5a8062-d5f0-46cf-bef2-29c5b1a26488

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q t d : Nat)
    (hd1 : 1 ≤ d) (hdt : d ≤ t) (ht : 2 * t ≤ q + 2) :
    d + 2 * (t - d) ≤ q + 1 := by omega
