-- Prove2me | solution 1 for cert246Data.moment_rows_level_3
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:43:29.191285+00:00
-- url     : https://prove2.me/submissions/8b05c780-5507-4575-9702-7d483ce80865

import Definitions.hex_a4.hex_aa.Def_PG246_Level3Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem solution (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift3 cert246Data.nilLevelPmask3 cert246Data.nilLevelWidth3 cert246Data.nilLevelMask3 cert246Data.nilLevelShift2 cert246Data.nilLevelPmask2 cert246Data.nilLevelWidth2 cert246Data.nilLevelMask2 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 3 cert246Data.nilLevelT3 cert246Data.nilLevelT2 t (t + 1) (t * (t + 1) / 2) = true := by
  interval_cases t <;> exact Eq.refl true
