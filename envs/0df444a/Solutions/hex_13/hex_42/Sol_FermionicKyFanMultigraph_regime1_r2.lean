-- Prove2me | solution 1 for FermionicKyFanMultigraph.regime1_r2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:41:34.145975+00:00
-- url     : https://prove2.me/submissions/c3b1c3b2-7e2b-4749-acfd-2cf9e2d2b8a1

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (a : Int) (ha : 1 ≤ a) :
    0 < a * (2 + 1) * (3 * 2 + 1) - 2 * (2 - 1) * (4 * 2 + 1) := by
  omega
