-- Prove2me | solution 1 for Tao2026ADMM.step_unique
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:01:25.076525+00:00
-- url     : https://prove2.me/submissions/9002e130-f8cc-49d2-90d9-de59a486ce56

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib
open Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : E → ℝ) {β : ℝ} (hβ : 0 < β) (y z xs : E)
    (h : IsSubgradient θ xs (z - β • (xs + y))) :
    IsMinOn (xObj θ β y z) Set.univ xs ∧
      ∀ x', IsMinOn (xObj θ β y z) Set.univ x' → x' = xs := by
  have key : ∀ w, xObj θ β y z xs + β / 2 * ‖w - xs‖ ^ 2 ≤ xObj θ β y z w := by
    intro w
    have h1 := h w
    have e1 : w + y = (xs + y) + (w - xs) := by abel
    have e2 : ‖w + y‖ ^ 2 = ‖xs + y‖ ^ 2 + 2 * ⟪xs + y, w - xs⟫ + ‖w - xs‖ ^ 2 := by
      rw [e1, norm_add_sq_real]
    have e3 : ⟪z, w + y⟫ = ⟪z, xs + y⟫ + ⟪z, w - xs⟫ := by rw [e1, inner_add_right]
    rw [inner_sub_left, real_inner_smul_left] at h1
    unfold xObj
    rw [e2, e3]
    nlinarith
  refine ⟨isMinOn_iff.mpr fun w _ => ?_, fun x' hx' => ?_⟩
  · have := key w
    have : 0 ≤ β / 2 * ‖w - xs‖ ^ 2 := by positivity
    linarith
  · have h2 := isMinOn_iff.mp hx' xs (Set.mem_univ _)
    have h3 := key x'
    have h4 : ‖x' - xs‖ ^ 2 ≤ 0 := by
      by_contra hc
      push_neg at hc
      have : 0 < β / 2 * ‖x' - xs‖ ^ 2 := by positivity
      linarith
    have h5 : ‖x' - xs‖ = 0 := by
      have := norm_nonneg (x' - xs)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h5)


