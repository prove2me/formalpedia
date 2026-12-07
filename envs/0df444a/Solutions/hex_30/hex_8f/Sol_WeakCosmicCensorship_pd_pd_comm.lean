-- Prove2me | solution 1 for WeakCosmicCensorship.pd_pd_comm
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T09:02:34.898937+00:00
-- url     : https://prove2.me/submissions/2a48a150-55d1-439b-aa60-8d7cd05f1fa5

import Mathlib
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- Mixed chart partial derivatives of a `C^2` scalar field commute. -/
theorem solution (a b : Fin 4) (f : Coords → ℝ) (x : Coords)
    (hf : ContDiffAt ℝ 2 f x) :
    pd a (fun y => pd b f y) x = pd b (fun y => pd a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir a) x)
  simp only [pd, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir a) (dir b)
