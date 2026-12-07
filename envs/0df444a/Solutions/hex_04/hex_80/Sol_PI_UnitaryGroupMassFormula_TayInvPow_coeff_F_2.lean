-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.TayInvPow.coeff_F
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:40.418984+00:00
-- url     : https://prove2.me/submissions/3df8b7d3-e5e2-4988-b3dd-53cca46451f6

import Definitions.hex_e8.hex_fa.Def_Formalism_PeriodIntegrals_TayInvPow
import Definitions.hex_e9.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TaylorInversePower_SumMultinomialSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.TayInvPow
open MvPowerSeries
variable {σ : Type*} {A : Type*} [CommRing A]
theorem solution (c : σ →₀ A) (t : A) (k : ℕ) (β : σ →₀ ℕ) : coeff β (F c t k) = cf c t k β := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
