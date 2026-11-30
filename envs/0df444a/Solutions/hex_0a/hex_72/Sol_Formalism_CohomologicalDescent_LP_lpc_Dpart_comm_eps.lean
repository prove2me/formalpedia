-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_Dpart_comm_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:44:38.260429+00:00
-- url     : https://prove2.me/submissions/dbb4e6d2-78db-4f25-a056-a24673fab5d5

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_93.hex_db.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_commute_unitSecond
import Theorems.hex_f7.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_commute_of_ne
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (EM : R → R → Module.End K M) (i j : ℕ) (hij : i ≤ j) (a b c d : R) :
    Commute (Dpart K EM i a b : Module.End K (Tens R P M n)) (epsY K n j c d) := by
  unfold epsY
  split_ifs with h
  · unfold Dpart
    refine (onModule_commute_unitSecond K _ _ _ _).add_left (Commute.sum_left _ _ _ fun s hs => ?_)
    refine unitSecond_commute_of_ne K ?_ _ _ _ _
    intro e
    have h1 := (Finset.mem_filter.1 hs).2
    rw [e] at h1
    simp at h1
    omega
  · exact Commute.zero_right _
end Formalism.CohomologicalDescent.LP
