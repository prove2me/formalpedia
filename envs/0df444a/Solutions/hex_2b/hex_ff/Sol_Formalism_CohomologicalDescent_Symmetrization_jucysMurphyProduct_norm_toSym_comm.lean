-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_norm_toSym_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:00:03.718328+00:00
-- url     : https://prove2.me/submissions/05d3e3ee-5ab8-4c4e-aa80-fd3136d0a0df

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_ea.hex_08.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_toSym_eq_sum_perm
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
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

theorem solution (h2 : AAComm) (S : HidaSetting k V P R) (n : ℕ) (z : Tens R P S.W n) :
    AA k S.EW n S.w (NmS k (toSym k z)) = NmS k (toSym k (AA k S.EW n S.w z)) := by
  rw [norm_toSym_eq_sum_perm, norm_toSym_eq_sum_perm, map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hc := ((h2 k R P S.W S.EW (generators_satisfy_gl_relations S) n σ).2.2 S.w).2
  rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply]

