-- Prove2me | solution 1 for LefebvreLemmas.ineq_sub_sq_div_two_le_log_one_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:53:46.653047+00:00
-- url     : https://prove2.me/submissions/b5f0355b-0ab4-46b4-8fc1-33721192eebd

import Mathlib
set_option autoImplicit false
theorem solution (x : ℝ) (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let F := fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (t ^ 2 / (1 + t)) t := by
    have hn : 1 + t ≠ 0 := by linarith
    dsimp only [F]
    convert! (((hasDerivAt_id t).const_add 1).log hn).sub ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)) using 1 <;> dsimp <;> field_simp [hn] <;> ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    positivity
  have h := hm (le_refl (0:ℝ)) hx hx
  norm_num [F] at h
  linarith
