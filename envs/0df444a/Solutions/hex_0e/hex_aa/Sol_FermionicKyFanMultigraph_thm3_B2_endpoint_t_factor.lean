-- Prove2me | solution 1 for FermionicKyFanMultigraph.thm3_B2_endpoint_t_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:39:02.570569+00:00
-- url     : https://prove2.me/submissions/9cc395c5-5459-43c0-a74f-bc69194853bf

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (L t S : Int) :
    S * S + L * t - (L + t) * S = (S - L) * (S - t) := by
  grind
