-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.weight_content_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:37:07.364404+00:00
-- url     : https://prove2.me/submissions/830b3d9e-c3da-41f7-8d7e-24c415000f8a

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_f2.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_eq_sum_roots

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
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {n : ℕ} (g : Fin n → R × P) (j : Fin n) (b' : R) :
    beta (cont (Function.update g j (b', (g j).2))) + Pi.single (Sum.inr b') 1 - Pi.single (Sum.inr (g j).1) 1 =
      beta (cont g) := by
  rw [weight_content_eq_sum_roots, weight_content_eq_sum_roots,
    ← Finset.add_sum_erase Finset.univ (fun s => letterRoot (Function.update g j (b', (g j).2) s)) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun s => letterRoot (g s)) (Finset.mem_univ j)]
  have h : ∑ s ∈ Finset.univ.erase j, letterRoot (Function.update g j (b', (g j).2) s) =
      ∑ s ∈ Finset.univ.erase j, letterRoot (g s) :=
    Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [h, Function.update_self]
  unfold letterRoot
  simp only
  abel
end Formalism.CohomologicalDescent.Symmetrization
