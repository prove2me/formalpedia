-- Prove2me | solution 2 for P2M_Formalism_InvariantFactorPaths_PW_fock_zero_left__85aaa0c1d77b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:35:06.73053+00:00
-- url     : https://prove2.me/submissions/ca41e70f-f78d-4984-b7b1-cff29da9b875

import Mathlib
import Definitions.hex_2a.hex_d2.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementD
import Definitions.hex_be.hex_ea.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_FischerAdjointnessHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open MvPolynomial Finset Formalism.GM.M
variable {p : ℕ} [Fact p.Prime] {σ : Type}
theorem solution (G : MvPolynomial σ ℚ_[p]) : fock p 0 G = 0 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
