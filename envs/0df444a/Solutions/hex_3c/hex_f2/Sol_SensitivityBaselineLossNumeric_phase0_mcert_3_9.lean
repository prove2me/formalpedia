-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_3_9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:46:47.08572+00:00
-- url     : https://prove2.me/submissions/5f8d217b-bf3e-4605-98e6-77643e80f6b0

import Definitions.hex_66.hex_c6.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_09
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


theorem _root_.solution : Certified phase0 input0 output0 3 9 phase0_mdual_3_9  := by
  decide +kernel


