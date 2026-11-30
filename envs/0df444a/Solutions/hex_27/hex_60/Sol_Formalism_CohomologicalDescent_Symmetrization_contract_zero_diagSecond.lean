-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_zero_diagSecond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:08.546798+00:00
-- url     : https://prove2.me/submissions/8d3b1688-f748-4863-8a7a-b9a0d8edee8c

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1b.hex_e6.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_apply_cons
import Theorems.hex_5d.hex_21.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply_eval
import Theorems.hex_66.hex_40.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_apply_formula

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (c d : R) (v : R × P) (z : Tens R P S.W (n + 1)) :
    contr k 0 v (diagY k S.EW c d z) =
      diagY k S.EW c d (contr k 0 v z) + (if v.1 = c then contr k 0 (d, v.2) z else 0) := by
  funext g
  simp only [contract_zero_apply_cons, diagY, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply,
    Finset.sum_apply, onModule_apply_eval, unitSecond_apply_formula, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
  by_cases hc : v.1 = c
  · simp only [hc, if_true, contract_zero_apply_cons]
    abel
  · simp only [hc, if_false, Pi.zero_apply]
    abel
end Formalism.CohomologicalDescent.Symmetrization
