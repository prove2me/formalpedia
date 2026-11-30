-- Prove2me | solution 1 for PI.EntAtD.W.zf_dRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:31:32.471361+00:00
-- url     : https://prove2.me/submissions/d33aa9a4-75a9-4c25-bb0f-8dc665ca57d0

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
import Theorems.hex_1c.hex_f3.Thm_P2M_PI_EntAtD_W_pderiv_comm__515fe0b661ad
import Theorems.hex_c7.hex_f9.Thm_PI_EntAtD_W_pd_inr_X_inl
import Theorems.hex_95.hex_00.Thm_PI_EntAtD_W_dRow_apply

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
theorem _root_.solution (t : H) (r : ℕ) (b : Fin N1) (h : PolyXZ H N0 N1)
    (hh : ∀ a b, pderiv (Sum.inr ((false, t), a, b)) h = 0) :
    ∀ a b', pderiv (Sum.inr ((false, t), a, b')) (dRow (N0 := N0) t r b h) = 0 := by
  intro a b'
  rw [dRow_apply, map_sum]
  apply Finset.sum_eq_zero
  intro a' _
  rw [Derivation.leibniz, pderiv_comm' (Sum.inr ((false, t), a, b')), hh, map_zero, smul_zero, zero_add,
    pd_inr_X_inl, smul_zero]
end PI.EntAtD.W
