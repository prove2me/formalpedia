-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_0_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:27:20.905318+00:00
-- url     : https://prove2.me/submissions/28735050-6bb4-4973-b7d4-1a060a78f60f

import Definitions.hex_55.hex_7a.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_05
import Definitions.hex_ac.hex_13.Def_Sensitivity214439_Phase0_Solutions_BaselineLossData
import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


open SensitivityBaselineLossNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false


theorem _root_.solution : Certified phase0 input0 output0 0 5 phase0_mdual_0_5  := by
  decide +kernel


