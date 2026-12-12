-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.clifford_d3_capacity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:36:56.558048+00:00
-- url     : https://prove2.me/submissions/66f98620-87a1-465c-a5d1-c94661cf32e1

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (n np nn kd : Nat)
    (htot : np + nn + kd = 2 * n)
    (hker : kd + 4 * nn ≥ 2 * n) :
    (np : Int) - (nn : Int) ≤ 2 * ((n / 2 : Nat) : Int) := by
  omega
