-- Prove2me | solution 2 for PI.OrbShared.ExpSum.coeff_exp_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:20.286683+00:00
-- url     : https://prove2.me/submissions/b8071654-fd6c-44de-851d-d20d40aebffa

import Mathlib
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbShared PI.OrbShared.ExpSum
open MvPowerSeries
variable {K : Type*} [Field K] [CharZero K]
theorem solution (n : ℕ) : PowerSeries.coeff n (PowerSeries.exp K) = ((n.factorial : K))⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
