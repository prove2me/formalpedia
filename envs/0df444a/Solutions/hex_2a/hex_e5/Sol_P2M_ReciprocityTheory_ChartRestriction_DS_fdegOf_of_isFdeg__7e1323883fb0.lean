-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_fdegOf_of_isFdeg__7e1323883fb0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:54:26.61526+00:00
-- url     : https://prove2.me/submissions/a36f057b-263f-416d-8fae-774e12932112

import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {μ : Measure (Formalism.REAL.UJ ε)} {d : ℝ}
    (hd : Formalism.MainNotions.S.IsFdeg μ σ d) {w : H} (hw : w ≠ 0) : Formalism.MainNotions.S.fdegOf μ σ w = d := by
  obtain ⟨hd0, hd⟩ := hd
  obtain ⟨-, he⟩ := hd w w w w
  have h1 : (fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.coefOn σ w w g * star (Formalism.MainNotions.S.coefOn σ w w g)) =
      fun g : Formalism.REAL.UJ ε => ((‖Formalism.MainNotions.S.coefOn σ w w g‖ ^ 2 : ℝ) : ℂ) := by
    funext g
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hw2 : ⟪w, w⟫_ℂ = ((‖w‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K w
  rw [h1, integral_complex_ofReal, hw2] at he
  have hint : (∫ g, ‖Formalism.MainNotions.S.coefOn σ w w g‖ ^ 2 ∂μ) = ‖w‖ ^ 4 / d := by
    have h2 : ((∫ g, ‖Formalism.MainNotions.S.coefOn σ w w g‖ ^ 2 ∂μ : ℝ) : ℂ) = ((‖w‖ ^ 4 / d : ℝ) : ℂ) := by
      rw [he]
      push_cast
      ring
    exact_mod_cast h2
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [Formalism.MainNotions.S.fdegOf, hint, div_div_cancel₀ (pow_ne_zero 4 hw')]
end ReciprocityTheory.ChartRestriction.DS
