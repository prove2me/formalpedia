-- Prove2me | solution 2 for PI.QnZeroLevelWork.skip_one_eq_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:33.367495+00:00
-- url     : https://prove2.me/submissions/68823a57-a2a0-4d24-a02a-3451dfce8274

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_c8.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroLevelIndex_SecondMinorZeroLevelFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.QnZeroLevelWork
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
theorem solution {t : ℕ} (i : Fin (t + 1)) (j : Fin t) : skip1 i j = i.succAbove j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
