-- Prove2me | solution 1 for BesselWronskianParity.small_beta_trig_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:58:27.806216+00:00
-- url     : https://prove2.me/submissions/10f47126-6442-47c6-bfc6-3ca15e9d92a9

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (s : Int) :
    (1 - 2) * (3 * s - 4 * s * s * s) + (1 + 2) * s = 4 * s * s * s := by
  grind
