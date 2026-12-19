-- Prove2me | solution 1 for cert246Data.moment_rows_last_three
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:50:02.551504+00:00
-- url     : https://prove2.me/submissions/f26ff2ab-0803-4b4e-8fca-22f4e75e42ed

import Definitions.hex_e2.hex_8c.Def_PG246_LastLevelsData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem solution (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift22 cert246Data.nilLevelPmask22 cert246Data.nilLevelWidth22 cert246Data.nilLevelMask22 cert246Data.nilLevelShift21 cert246Data.nilLevelPmask21 cert246Data.nilLevelWidth21 cert246Data.nilLevelMask21 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 22 cert246Data.nilLevelT22 cert246Data.nilLevelT21 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift23 cert246Data.nilLevelPmask23 cert246Data.nilLevelWidth23 cert246Data.nilLevelMask23 cert246Data.nilLevelShift22 cert246Data.nilLevelPmask22 cert246Data.nilLevelWidth22 cert246Data.nilLevelMask22 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 23 cert246Data.nilLevelT23 cert246Data.nilLevelT22 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift24 cert246Data.nilLevelPmask24 cert246Data.nilLevelWidth24 cert246Data.nilLevelMask24 cert246Data.nilLevelShift23 cert246Data.nilLevelPmask23 cert246Data.nilLevelWidth23 cert246Data.nilLevelMask23 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 24 cert246Data.nilLevelT24 cert246Data.nilLevelT23 t (t + 1) (t * (t + 1) / 2) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> interval_cases t <;> exact Eq.refl true
