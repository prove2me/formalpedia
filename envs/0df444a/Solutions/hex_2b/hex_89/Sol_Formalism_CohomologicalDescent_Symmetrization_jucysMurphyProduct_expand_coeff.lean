-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_expand_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:49:02.098706+00:00
-- url     : https://prove2.me/submissions/4031f89c-7871-4977-bf71-ae2ebd15444f

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_6a.hex_3d.Thm_Formalism_CohomologicalDescent_Symmetrization_eval_jucysMurphyPoly_eq_product
import Theorems.hex_82.hex_66.Thm_Formalism_CohomologicalDescent_Symmetrization_prod_X_sub_C_coeff_top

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {K R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] [Fintype R]
  {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (EM : R → R → Module.End K M) (t : K) :
    (AA K EM n t : Module.End K (Tens R P M n)) =
      t ^ n • (1 : Module.End K (Tens R P M n)) + ∑ a : Fin n, t ^ a.val • (AApoly K EM n).coeff a.val := by
  have htop := prod_X_sub_C_coeff_top n (fun j => (xJM K EM j : Module.End K (Tens R P M n)))
  have hdeg : (AApoly K EM n : (Module.End K (Tens R P M n))[X]).natDegree < n + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 htop.2)
  have hn : (AApoly K EM n : (Module.End K (Tens R P M n))[X]).coeff n = 1 := htop.1
  have hev : evalAtCentral K t (AApoly K EM n : (Module.End K (Tens R P M n))[X]) =
      eval₂ (RingHom.id _) (t • 1) (AApoly K EM n : (Module.End K (Tens R P M n))[X]) := rfl
  rw [← eval_jucysMurphyPoly_eq_product, hev, eval₂_eq_sum_range' _ hdeg, Finset.sum_range_succ, Finset.sum_range, add_comm, hn]
  congr 1
  · simp [_root_.smul_pow]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [_root_.smul_pow]
end Formalism.CohomologicalDescent.Symmetrization
