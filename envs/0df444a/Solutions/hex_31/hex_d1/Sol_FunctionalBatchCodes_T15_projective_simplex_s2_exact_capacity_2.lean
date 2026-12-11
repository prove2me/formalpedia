-- Prove2me | solution 2 for FunctionalBatchCodes.T15_projective_simplex_s2_exact_capacity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:18:02.845492+00:00
-- url     : https://prove2.me/submissions/e1931892-f057-41db-a7f5-33aeab32a363

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q t d : Nat)
    (hd1 : 1 ≤ d) (hdt : d ≤ t) (ht : 2 * t ≤ q + 2) :
    d + 2 * (t - d) ≤ q + 1 := by
  omega
