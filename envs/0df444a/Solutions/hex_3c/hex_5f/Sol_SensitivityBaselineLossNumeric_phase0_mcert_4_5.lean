-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_4_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:50:40.12892+00:00
-- url     : https://prove2.me/submissions/ced77ec5-3994-49f2-8c57-227c08aea16d

import Definitions.hex_60.hex_37.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M04_05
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


theorem _root_.solution : Certified phase0 input0 output0 4 5 phase0_mdual_4_5  := by
  decide +kernel


