-- Prove2me | solution 1 for FermionicKyFanMultigraph.three_regime_threshold_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:41:17.42686+00:00
-- url     : https://prove2.me/submissions/0153be28-8375-43bb-9e06-d199351a5042

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r a : Int) :
    3 * a * r * r + 4 * a * r + a - 8 * r * r + 6 * r + 2
    = a * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) := by
  grind
