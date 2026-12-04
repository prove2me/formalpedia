-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_norm_toSym_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:33.621933+00:00
-- url     : https://prove2.me/submissions/00072c67-8721-4516-9aed-1a9364c8a726

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
import Theorems.hex_ea.hex_08.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_toSym_eq_sum_perm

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (h2 : AAComm) (S : HidaSetting k V P R) (n : ℕ) (z : Tens R P S.W n) :
    AA k S.EW n S.w (NmS k (toSym k z)) = NmS k (toSym k (AA k S.EW n S.w z)) := by
  rw [norm_toSym_eq_sum_perm, norm_toSym_eq_sum_perm, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have := ((h2 k R P S.W S.EW (generators_satisfy_gl_relations S) n σ).2.2 S.w).2
  have h4 := congrArg (fun T : Module.End k (Tens R P S.W n) => T z) this.eq
  simp only [Module.End.mul_apply] at h4
  exact h4.symm
end Formalism.CohomologicalDescent.Symmetrization
