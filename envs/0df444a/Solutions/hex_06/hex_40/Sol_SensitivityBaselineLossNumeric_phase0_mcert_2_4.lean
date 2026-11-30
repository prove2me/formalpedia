-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_2_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:39:58.725654+00:00
-- url     : https://prove2.me/submissions/c30929d0-a0a3-48ca-9587-cb9cae990e70

import Definitions.hex_62.hex_05.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M02_04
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


theorem _root_.solution : Certified phase0 input0 output0 2 4 phase0_mdual_2_4  := by
  decide +kernel


