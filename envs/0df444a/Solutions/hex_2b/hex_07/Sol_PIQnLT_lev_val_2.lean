-- Prove2me | solution 2 for PIQnLT.lev_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:09.764168+00:00
-- url     : https://prove2.me/submissions/5ef457f8-4587-42e6-952a-3da7d44150fd

import Mathlib
import Definitions.hex_5d.hex_38.Def_Formalism_FormalDegreeBessel_StatementRP
import Definitions.hex_6d.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_LzOutRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PIQnLT
open Formalism.REAL Formalism.QuantumDeterminants
variable {k i r' : ℕ}
theorem solution (j : Fin (2 * r' + k + 1)) : (levPos k i r' j).val = j.val + i := by 
  rfl
