-- Prove2me | solution 1 for FermionicKyFanMultigraph.complete_block_budget_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:38:12.330487+00:00
-- url     : https://prove2.me/submissions/5e7b83e6-1e73-4ca5-955c-6e3b5f382b23

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r a : Int) :
    a * r * (r - 1) + r * r * a * (a - 1) = (r * a) * (r * a - 1) := by
  grind
