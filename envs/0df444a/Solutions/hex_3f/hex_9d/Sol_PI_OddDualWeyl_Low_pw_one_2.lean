-- Prove2me | solution 2 for PI.OddDualWeyl.Low.pw_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:16.385864+00:00
-- url     : https://prove2.me/submissions/16471c4d-673a-4706-b990-0a7cdbcf6d06

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_48.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_MnrUpdateEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl PI.OddDualWeyl.Low
variable {R : Type*} [CommRing R]
theorem solution {k : ℕ} (ν : Fin k → ℕ) : pw R 1 ν = hw R le_rfl ν := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
