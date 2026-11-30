-- Prove2me | solution 1 for PositivityTheory.RgHe3.matrix_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:59.714137+00:00
-- url     : https://prove2.me/submissions/a774f522-fb94-4bc8-a742-8b3fe68dca6a

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_8b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_MatrixEntryBounds_MatrixBoundHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3
theorem _root_.solution : MatBd := by
  intro n ε M _ _ E _ _ Λ A v hv hA hoff Y
  have hsplit : actM E Y v - (∑ c : Fin n, Y c c * (Λ c : ℂ)) • v
      = ∑ a : Fin n, ∑ b : Fin n, Y a b • (E a b v - if a = b then (Λ a : ℂ) • v else 0) := by
    simp only [actM, LinearMap.sum_apply, LinearMap.smul_apply, smul_sub,
      Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_smul, mul_smul]
  rw [hsplit]
  have hb : ∀ a b : Fin n, ‖Y a b • (E a b v - if a = b then (Λ a : ℂ) • v else 0)‖
      ≤ ‖Y a b‖ * (A * ‖v‖) := by
    intro a b
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hab : a = b
    · subst hab
      simp [hv a]
      positivity
    · simp only [hab, if_false, sub_zero]
      exact hoff a b hab
  calc _ ≤ ∑ a : Fin n, ‖∑ b : Fin n, Y a b • (E a b v - if a = b then (Λ a : ℂ) • v else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖Y a b‖ * (A * ‖v‖) :=
        Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hb a b)
    _ = _ := by simp only [Finset.sum_mul, mul_assoc]
end PositivityTheory.RgHe3
