-- Prove2me | solution 1 for GlobalTheory.MBLow.Cl.FJD.deriv_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:10:39.40491+00:00
-- url     : https://prove2.me/submissions/10728ca7-1b2f-46e4-8cef-0b93230c9ef5

import Mathlib
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} (hf : Differentiable ℂ f) (Z W : E) :
    deriv (fun s : ℂ => f (Z + s • W)) 0 = fderiv ℂ f Z W := by
  have h1 : HasDerivAt (fun s : ℂ => Z + s • W) W 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const W).const_add Z
  have h2 := (hf (Z + (0:ℂ) • W)).hasFDerivAt.comp_hasDerivAt (0:ℂ) h1
  simp only [zero_smul, add_zero] at h2
  exact h2.deriv
