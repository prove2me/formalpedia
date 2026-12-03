-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_noReturn_analysis
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:37:54.835388+00:00
-- url     : https://prove2.me/submissions/95548cd1-b08d-4c16-98cf-74153dcd72fe

import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
open Filter Topology

theorem solution :
  ∀ (f g : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt f (g t) t) →
    (∀ t : ℝ, 0 ≤ t → 0 < f t → 0 < g t) →
    ∀ x : ℝ, 0 ≤ x → 0 < f x →
      ∀ y : ℝ, x ≤ y → f x ≤ f y := by
  intro f g hderiv hpositive x hx hfx y hxy
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun _ : ℝ => f x) (f' := fun _ : ℝ => 0)
    (B := f) (B' := g) (a := x) (b := y)
    continuousOn_const
    (fun t _ => (hasDerivAt_const t (f x)).hasDerivWithinAt)
    (le_refl (f x)) hderiv
  · intro t ht hboundary
    exact hpositive t (le_trans hx ht.1) (hboundary ▸ hfx)
  · exact ⟨hxy, le_refl y⟩
