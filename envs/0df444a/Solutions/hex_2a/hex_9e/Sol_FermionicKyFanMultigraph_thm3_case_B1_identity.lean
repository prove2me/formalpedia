-- Prove2me | solution 1 for FermionicKyFanMultigraph.thm3_case_B1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:38:28.879862+00:00
-- url     : https://prove2.me/submissions/070eab69-aa71-4d89-b948-1eca4d8943a6

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (L t d S : Int) :
    (S - L) * (L + S - 2 * d) - (t - d) * (t - d)
      = (S * S - L * L - t * t) + d * (2 * L + 2 * t - d - 2 * S) := by
  grind
