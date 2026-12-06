-- Prove2me | solution 1 for LeblSCV.BallPolydisc.sphere_contains_no_analytic_discs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:47:13.856043+00:00
-- url     : https://prove2.me/submissions/a5f01a74-a15d-4ec0-b7c6-90a11a77de3b

import Mathlib
import Definitions.hex_22.hex_df.Def_LeblSCV_BallPolydisc_unitSphere
import Definitions.hex_31.hex_53.Def_LeblSCV_BallPolydisc_ContainsNoAnalyticDiscs
open LeblSCV.BallPolydisc

theorem solution (n : ℕ) : ContainsNoAnalyticDiscs (unitSphere n) := by
  intro φ hφ hs
  obtain ⟨hd,hn⟩ := hφ
  obtain ⟨z,hz,w,hw,hne⟩ := hn
  let e := (EuclideanSpace.equiv (Fin n) ℂ).symm
  let f := fun x => e (φ x)
  have hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := e.differentiable.comp_differentiableOn hd
  have hnorm (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) 1) : ‖f x‖ = 1 := by
    have sq : ‖f x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hs hx
    nlinarith [norm_nonneg (f x)]
  have hm : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) z := by
    apply isMaxOn_iff.mpr
    intro x hx
    simp only [Function.comp_apply, hnorm x hx, hnorm z hz, le_refl]
  have h := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hf hz hm hw
  exact hne (e.injective h.symm)
