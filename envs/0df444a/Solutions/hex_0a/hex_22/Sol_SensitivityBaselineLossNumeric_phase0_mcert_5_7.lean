-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_5_7
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:56:29.159393+00:00
-- url     : https://prove2.me/submissions/e7da15dd-17bd-4c52-99f7-6cb1f2422c6f

import Definitions.hex_bd.hex_9c.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M05_07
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


theorem _root_.solution : Certified phase0 input0 output0 5 7 phase0_mdual_5_7  := by
  decide +kernel


