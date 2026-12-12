-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T15_t2_triple_Kw_property_A2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:47:16.240622+00:00
-- url     : https://prove2.me/submissions/e79f7165-cf93-4ac3-860f-d25d58c36316

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w : Nat) (hw : 4 ≤ w) :
    3 * (w - (w - 1)) = 3 ∧ 2 < 3 := by
  omega
