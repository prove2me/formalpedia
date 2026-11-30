-- Prove2me | solution 1 for PI.EntAtD.W.lap_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:21:44.781876+00:00
-- url     : https://prove2.me/submissions/d449f8df-bc56-4212-9eed-d2ee972d29f7

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
import Theorems.hex_1c.hex_f3.Thm_P2M_PI_EntAtD_W_pderiv_comm__515fe0b661ad
import Theorems.hex_30.hex_9d.Thm_PI_EntAtD_W_lap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD MvPolynomial
variable {H : Type} {N0 N1 : ℕ}
namespace PI.EntAtD.W
theorem _root_.solution (t : H) (f h : PolyXZ H N0 N1)
    (hf : ∀ a b, pderiv (Sum.inr ((true, t), a, b)) f = 0)
    (hh : ∀ a b, pderiv (Sum.inr ((false, t), a, b)) h = 0) :
    lapT N0 N1 t (f * h) = ∑ a : Fin N0, ∑ b : Fin N1,
      pderiv (Sum.inr ((false, t), a, b)) f * pderiv (Sum.inr ((true, t), a, b)) h := by
  rw [lap_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have e1 : pderiv (Sum.inr ((true, t), a, b)) (f * h) = f * pderiv (Sum.inr ((true, t), a, b)) h := by
    rw [Derivation.leibniz, hf, smul_zero, add_zero, smul_eq_mul]
  rw [e1, Derivation.leibniz, pderiv_comm' (Sum.inr ((false, t), a, b)), hh, map_zero, smul_zero, zero_add,
    smul_eq_mul, mul_comm]
end PI.EntAtD.W
