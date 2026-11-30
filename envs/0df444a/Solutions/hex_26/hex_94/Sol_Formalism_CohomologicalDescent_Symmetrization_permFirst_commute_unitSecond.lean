-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.permFirst_commute_unitSecond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:32.795672+00:00
-- url     : https://prove2.me/submissions/c0d9979c-9a4e-4029-a2d4-cedb37c84c64

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_08.hex_48.Thm_Formalism_CohomologicalDescent_Symmetrization_permFirst_apply
import Theorems.hex_6d.hex_df.Thm_Formalism_CohomologicalDescent_Symmetrization_update_first_snd_eq
import Theorems.hex_c4.hex_e0.Thm_Formalism_CohomologicalDescent_Symmetrization_unitOnTensor_apply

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : R) :
    Commute (permX k σ : Module.End k (Tens R P M n)) (unitY k i a b) := by
  refine LinearMap.ext fun z => funext fun g => ?_
  simp only [Module.End.mul_apply, unitOnTensor_apply, permFirst_apply]
  split_ifs with h
  · congr 1
    funext s
    refine Prod.ext ?_ ?_
    · by_cases hs : s = i
      · subst hs; simp
      · simp [Function.update_of_ne hs]
    · by_cases hs : s = i
      · subst hs
        simp only [Function.update_self]
        exact (update_first_snd_eq g s b (σ s)).symm
      · simp only [Function.update_of_ne hs]
        exact (update_first_snd_eq g i b (σ s)).symm
  · rfl
end Formalism.CohomologicalDescent.Symmetrization
