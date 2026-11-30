-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_positionCasimir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:00.655032+00:00
-- url     : https://prove2.me/submissions/9b8b395b-a0da-4afe-a1ea-04aa12eaa8d0

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_4b.hex_75.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_commute_onModule
import Theorems.hex_45.hex_74.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_mul_unitSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (EM : R → R → Module.End k M) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (permY k σ * Om k EM i : Module.End k (Tens R P M n)) = Om k EM (σ i) * permY k σ := by
  simp only [Om, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [← mul_assoc, permSecond_mul_unitSecond, mul_assoc, (permSecond_commute_onModule k σ _).eq, ← mul_assoc]
end Formalism.CohomologicalDescent.Symmetrization
