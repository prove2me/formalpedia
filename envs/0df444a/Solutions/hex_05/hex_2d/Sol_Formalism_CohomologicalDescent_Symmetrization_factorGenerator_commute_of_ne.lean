-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.factorGenerator_commute_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:44:41.681257+00:00
-- url     : https://prove2.me/submissions/389438fe-7229-4a2d-ad17-4ec4fcb4d8b3

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_f7.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_commute_of_ne
import Theorems.hex_93.hex_db.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_commute_unitSecond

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
theorem _root_.solution (EM : R → R → Module.End k M) (i j : ℕ) (hij : i ≠ j) (a b c d : R) :
    Commute (factorGenerator k EM n i a b : Module.End k (Tens R P M n)) (factorGenerator k EM n j c d) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd rfl hij
    | succ j =>
      simp only [factorGenerator]
      split_ifs
      · exact onModule_commute_unitSecond k _ _ _ _
      · exact Commute.zero_right _
  | succ i =>
    cases j with
    | zero =>
      simp only [factorGenerator]
      split_ifs
      · exact (onModule_commute_unitSecond k _ _ _ _).symm
      · exact Commute.zero_left _
    | succ j =>
      simp only [factorGenerator]
      split_ifs
      · exact unitSecond_commute_of_ne k (fun e => hij (by simpa using congrArg Fin.val e)) _ _ _ _
      · exact Commute.zero_right _
      · exact Commute.zero_left _
      · exact Commute.zero_left _
end Formalism.CohomologicalDescent.Symmetrization
