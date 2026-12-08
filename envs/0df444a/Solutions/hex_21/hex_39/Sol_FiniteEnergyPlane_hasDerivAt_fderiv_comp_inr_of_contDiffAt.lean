-- Prove2me | solution 1 for FiniteEnergyPlane.hasDerivAt_fderiv_comp_inr_of_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-08T18:12:49.252526+00:00
-- url     : https://prove2.me/submissions/d323dd8c-347b-4887-ac7f-2c3dea8b223a

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Mixed partial derivatives of a `C²` map `A : ℝ × E → G` commute: the `τ`-derivative at `0` of
the partial derivative `D_z A(τ, z)` is the derivative in `z` of `z' ↦ ∂_τ A(0, z')`. -/
theorem hasDerivAt_fderiv_comp_inr_of_contDiffAt_aux {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (A : ℝ × E → G) (z : E)
    (hA : ContDiffAt ℝ 2 A (0, z)) :
    HasDerivAt (fun τ : ℝ => (fderiv ℝ A (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (fderiv ℝ (fun z' => fderiv ℝ A (0, z') (1, 0)) z) 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) (0, z) :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set D2 := fderiv ℝ (fderiv ℝ A) (0, z)
  have h1 : HasDerivAt (fun τ : ℝ => fderiv ℝ A (τ, z)) (D2 (1, 0)) 0 := by
    have hl : HasDerivAt (fun τ : ℝ => ((τ, z) : ℝ × E)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
    exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 := h1.clm_comp (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ ℝ E))
  have h3 : HasFDerivAt (fun z' => fderiv ℝ A (0, z') (1, 0))
      ((fderiv ℝ A (0, z)).comp (0 : E →L[ℝ] ℝ × E) +
        (D2.comp (ContinuousLinearMap.inr ℝ ℝ E)).flip ((1 : ℝ), (0 : E))) z :=
    (hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (0 : ℝ) z)).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : E)) z)
  have hs := hA.isSymmSndFDerivAt (by simp [minSmoothness])
  refine h2.congr_deriv ?_
  rw [h3.fderiv]
  ext h
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_zero,
    add_zero, ContinuousLinearMap.zero_apply, zero_add]
  exact hs _ _

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (A : ℝ × E → G) (z : E)
    (hA : ContDiffAt ℝ 2 A (0, z)) :
    HasDerivAt (fun τ : ℝ => (fderiv ℝ A (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (fderiv ℝ (fun z' => fderiv ℝ A (0, z') (1, 0)) z) 0 :=
  hasDerivAt_fderiv_comp_inr_of_contDiffAt_aux A z hA
