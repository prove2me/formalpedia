-- Prove2me | solution 1 for Arxiv2401_10389.forward_model_gradient
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T15:17:47.817943+00:00
-- url     : https://prove2.me/submissions/b3a0c494-1c06-4b87-9468-3272a3c716ff

import Definitions.hex_e4.hex_4c.Def_Arxiv2401_10389_Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Matrix Arxiv2401_10389

theorem solution {Ne Ns : ℕ} (R : Matrix (Fin Ne) (Fin Ns) ℂ) (γ : Fin Ns → ℂ)
    (T : Matrix (Fin Ne) (Fin Ns) ℂ) (u : Fin Ne → ℂ) :
    HasFDerivAt (forwardModel R γ T)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (forwardGradient R γ T u))) u := by
  let H := transferMatrix R γ T
  let L : (Fin Ne → ℂ) →L[ℂ] (Fin Ne → ℂ) := LinearMap.toContinuousLinearMap (Matrix.toLin' H)
  apply hasFDerivAt_pi'.2
  intro i
  let e : (Fin Ne → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hrow : e.comp (LinearMap.toContinuousLinearMap (Matrix.toLin' (forwardGradient R γ T u))) =
      e u • (e.comp L) + (e.comp L) u • e := by
    ext v : 1
    change (forwardGradient R γ T u *ᵥ v) i =
      u i * (H *ᵥ v) i + (H *ᵥ u) i * v i
    rw [forwardGradient, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Matrix.mulVec_diagonal]
    exact add_comm _ _
  change HasFDerivAt (fun v => e v * (e.comp L) v) (e.comp _) u
  rw [hrow]
  exact (e.hasFDerivAt (x := u)).mul ((e.comp L).hasFDerivAt (x := u))
