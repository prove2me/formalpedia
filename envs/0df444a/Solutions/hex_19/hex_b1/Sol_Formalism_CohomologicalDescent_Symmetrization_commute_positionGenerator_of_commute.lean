-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.commute_positionGenerator_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:36:55.871952+00:00
-- url     : https://prove2.me/submissions/098817fa-cbcb-48cb-b8c4-f4db48b6bd4d

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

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
theorem _root_.solution (EM : R → R → Module.End k M) (T : Module.End k (Tens R P M n))
    (h0 : ∀ a b, Commute T (onM k (EM a b))) (h1 : ∀ j a b, Commute T (unitY k j a b)) :
    ∀ a b c, Commute T (factorGenerator k EM n a b c)
  | 0, b, c => h0 b c
  | (a + 1), b, c => by
    simp only [factorGenerator]
    split_ifs
    · exact h1 _ _ _
    · exact Commute.zero_right _
end Formalism.CohomologicalDescent.Symmetrization
