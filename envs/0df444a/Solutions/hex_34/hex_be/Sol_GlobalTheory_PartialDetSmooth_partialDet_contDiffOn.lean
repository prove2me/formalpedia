-- Prove2me | solution 1 for GlobalTheory.PartialDetSmooth.partialDet_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T11:29:22.033568+00:00
-- url     : https://prove2.me/submissions/4d19b699-8526-4ec2-8898-7ea852783c1f

import Mathlib

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff

theorem solution : ∀ (d : ℕ) (N : Set ((Fin d → ℂ) × (Fin d → ℂ)))
    (G : (Fin d → ℂ) × (Fin d → ℂ) → Fin d → ℂ), IsOpen N → ContDiffOn ℝ ∞ G N →
    ContDiffOn ℝ ∞ (fun p : (Fin d → ℂ) × (Fin d → ℂ) =>
      (fderiv ℝ (fun ξ => G (p.1, ξ)) p.2).det) N := by
  intro d N G hN hG
  have hdet : ContDiff ℝ ∞ (fun f : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => f.det) := by
    classical
    let E := Fin d → ℂ
    let b := Module.finBasis ℝ E
    let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun j => LinearMap.toContinuousLinearMap (b.coord j)
    have key : ∀ f : E →L[ℝ] E, f.det = ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i, c (σ i) (f (b i)) := by
      intro f
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      simp [c, LinearMap.toMatrix_apply]
    rw [show (fun f : E →L[ℝ] E => f.det) = fun f => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i, c (σ i) (f (b i)) from funext key]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
    exact (c (σ i)).contDiff.comp (ContinuousLinearMap.apply ℝ E (b i)).contDiff
  have hF : ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p) N :=
    hG.fderiv_of_isOpen hN (by simp)
  have hC : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ G p).comp
      (ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin d → ℂ))) N := by
    exact (ContinuousLinearMap.compL ℝ _ _ _ |>.flip (ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin d → ℂ))).contDiff.comp_contDiffOn hF
  refine (hdet.comp_contDiffOn hC).congr fun p hp => ?_
  have hGd : DifferentiableAt ℝ G p :=
    (hG.contDiffAt (hN.mem_nhds hp)).differentiableAt (by simp)
  have : (fun ξ => G (p.1, ξ)) = G ∘ fun ξ => (p.1, ξ) := rfl
  simp only [Function.comp]
  congr 1
  rw [this, fderiv_comp _ (by simpa using hGd) (differentiableAt_const _ |>.prodMk differentiableAt_id)]
  rw [show fderiv ℝ (fun ξ : Fin d → ℂ => (p.1, ξ)) p.2 = ContinuousLinearMap.inr ℝ _ _ from ?_]
  exact ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).fderiv
