-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.sum_ordered_pairs_eq_sum_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:43.353739+00:00
-- url     : https://prove2.me/submissions/75f45265-f78c-4879-8089-a7813d0a4c3e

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {G : Type*} [AddCommGroup G] (n : ℕ) (φ : Fin (n + 1) → Fin (n + 1) → G) :
    ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), (φ j l + φ l j) = ∑ s, ∑ t : Fin n, φ s (s.succAbove t) := by
  have h1 : ∀ s, ∑ t : Fin n, φ s (s.succAbove t) =
      ∑ t', (if s < t' then φ s t' else 0) + ∑ t', (if t' < s then φ s t' else 0) := by
    intro s
    rw [← Finset.sum_add_distrib, Fin.sum_univ_succAbove _ s]
    simp only [lt_self_iff_false, if_false, add_zero, zero_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_or_gt_of_ne (Fin.succAbove_ne s t) with h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, not_lt_of_gt h]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_filter]
  congr 1
  rw [Finset.sum_comm]
end Formalism.CohomologicalDescent.Symmetrization
