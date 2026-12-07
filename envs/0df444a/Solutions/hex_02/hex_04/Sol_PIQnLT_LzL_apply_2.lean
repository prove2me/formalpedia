-- Prove2me | solution 2 for PIQnLT.LzL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:15.912927+00:00
-- url     : https://prove2.me/submissions/fd4ab828-fdb6-4698-85d0-b367668f612b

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
theorem solution (X : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ) : LzL k i r' X = Lz k i r' X := by 
  rfl
