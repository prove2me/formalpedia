-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.x_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:44:29.814999+00:00
-- url     : https://prove2.me/submissions/eac4eee5-364c-4191-abce-5ea54e23a50c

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
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem solution : XLattice := by
  intro O K R P M _ _ _ _ _ _ _ _ _ _ EM L hL n j z hz g
  simp only [xJM, Om, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
    Module.End.mul_apply, unitY, LinearMap.pi_apply, onM]
  refine add_mem (Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun b' _ => ?_)
    (Submodule.sum_mem _ fun j' _ => hz _)
  split_ifs
  · exact hL _ _ _ (hz _)
  · simp

