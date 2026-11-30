-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.exists_perm_of_content_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:44:40.789081+00:00
-- url     : https://prove2.me/submissions/666a02bb-f2d7-45b1-8062-f1d2616470fe

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1f.hex_01.Thm_Formalism_CohomologicalDescent_Symmetrization_count_content_eq_card_fiber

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
variable {ι : Type*} {n : ℕ}
variable [DecidableEq ι]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (g g' : Fin n → ι) (h : cont g = cont g') : ∃ σ : Equiv.Perm (Fin n), g ∘ σ = g' := by
  have hc : ∀ v, Fintype.card {a // g' a = v} = Fintype.card {a // g a = v} := by
    intro v; rw [← count_content_eq_card_fiber, ← count_content_eq_card_fiber, h]
  let ev : ∀ v, {a // g' a = v} ≃ {a // g a = v} := fun v => Fintype.equivOfCardEq (hc v)
  refine ⟨(Equiv.sigmaFiberEquiv g').symm.trans ((Equiv.sigmaCongrRight ev).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  funext a
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (ev (g' a) _).2
end Formalism.CohomologicalDescent.Symmetrization
