-- Prove2me | solution 1 for Kyprianou.Ch06.closedRightHalfPlaneIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:50:44.456564+00:00
-- url     : https://prove2.me/submissions/843bbed3-8313-4c63-8897-d491ba55222a

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Topology

open Set Complex Filter
open scoped Topology

/-- An analytic identity on the positive real axis extends to the closed right half-plane. -/
theorem solution (f g : ℂ → ℂ)
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.re})
    (hg : DiffContOnCl ℂ g {z : ℂ | 0 < z.re})
    (he : ∀ q : ℝ, 0 < q → f (q : ℂ) = g (q : ℂ)) :
    ∀ z : ℂ, 0 ≤ z.re → f z = g z := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap
  have hacc : (1 : ℂ) ∈ closure ({z | f z = g z} \ {1}) := by
    apply closure_mono (show (fun q : ℝ => (q : ℂ)) '' Ioi 1 ⊆ _ from ?_)
    · apply image_closure_subset_closure_image continuous_ofReal
      exact ⟨1, by rw [closure_Ioi]; exact (show (1:ℝ) ∈ Ici 1 by simp), by simp⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨he q (lt_trans zero_lt_one hq), ?_⟩
      simpa using ne_of_gt (show (1:ℝ) < q from hq)
  have hEq : EqOn f g U :=
    (hf.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_mem_closure
      (hg.differentiableOn.analyticOnNhd hU) hc.isPreconnected (by simp [U]) hacc
  have hclosed : closure U = {z : ℂ | 0 ≤ z.re} := Complex.closure_setOfPred_lt_re 0
  intro z hz
  exact hEq.of_subset_closure hf.continuousOn hg.continuousOn subset_closure
    (Subset.rfl) (show z ∈ closure U by rw [hclosed]; exact hz)
