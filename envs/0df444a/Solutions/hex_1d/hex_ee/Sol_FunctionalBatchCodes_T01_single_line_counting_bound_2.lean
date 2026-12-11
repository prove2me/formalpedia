-- Prove2me | solution 2 for FunctionalBatchCodes.T01_single_line_counting_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:14:25.837247+00:00
-- url     : https://prove2.me/submissions/4ff62418-9e57-480f-81dc-dac76f5932d4

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (n nL t s1 s2 : Nat)
    (ht : t = s1 + s2) (hs1 : s1 ≤ nL) (hs2 : 2 * s2 ≤ n - nL) (hnL : nL ≤ n) :
    2 * t ≤ n + nL := by
  omega
