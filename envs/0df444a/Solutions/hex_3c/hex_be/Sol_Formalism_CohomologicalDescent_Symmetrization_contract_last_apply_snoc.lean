-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_last_apply_snoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:52:22.184818+00:00
-- url     : https://prove2.me/submissions/6e1e38ab-d395-4139-b901-ed4fdc14fab4

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_cc.hex_21.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_apply_eq_insertNth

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (v : R × P) (z : Tens R P M (n + 1)) (g) :
    contr k (Fin.last n) v z g = z (Fin.snoc g v) := by
  rw [contract_apply_eq_insertNth, Fin.insertNth_last']
end Formalism.CohomologicalDescent.Symmetrization
