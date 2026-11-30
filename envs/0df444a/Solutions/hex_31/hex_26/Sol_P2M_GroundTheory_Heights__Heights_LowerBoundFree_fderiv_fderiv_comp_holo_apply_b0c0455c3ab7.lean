-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_fderiv_fderiv_comp_holo_apply_b0c0455c3ab7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:09:48.923458+00:00
-- url     : https://prove2.me/submissions/16d9ff2e-7511-4506-8f83-fd4740971449

import Mathlib
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_98.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PLaplacianHoloComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open InnerProductSpace Laplacian Filter Topology
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (φ : ℂ → ℝ) (T : ℂ → ℂ) (t : ℂ)
    (hφ : ContDiffAt ℝ 2 φ (T t)) (hT : AnalyticAt ℂ T t) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (φ ∘ T)) t v v =
      fderiv ℝ (fderiv ℝ φ) (T t) (deriv T t * v) (deriv T t * v) +
        fderiv ℝ φ (T t) (deriv (deriv T) t * v * v) := by

  set A : ℂ → ℂ →L[ℝ] ℂ := fun s => ContinuousLinearMap.lsmul ℝ ℂ (deriv T s) with hAdef
  have hTev : ∀ᶠ s in 𝓝 t, AnalyticAt ℂ T s := hT.eventually_analyticAt
  have hφev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 φ (T s) :=
    hT.continuousAt.tendsto.eventually (hφ.eventually (by simp))
  have hfd : fderiv ℝ (φ ∘ T) =ᶠ[𝓝 t] fun s => (fderiv ℝ φ (T s)).comp (A s) := by
    filter_upwards [hTev, hφev] with s hs hs'
    have h1 : HasFDerivAt T
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv T s)).restrictScalars ℝ) s :=
      hs.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h2 := (hs'.differentiableAt (by norm_num)).hasFDerivAt.comp s h1
    rw [h2.fderiv]
    congr 1
    ext w
    simp [hAdef, mul_comm]

  have hT1 : HasFDerivAt T
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv T t)).restrictScalars ℝ) t :=
    hT.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hc : HasFDerivAt (fun s => fderiv ℝ φ (T s))
      ((fderiv ℝ (fderiv ℝ φ) (T t)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv T t)).restrictScalars ℝ)) t := by
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) (T t) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hd.hasFDerivAt.comp t hT1

  have hT2 : HasFDerivAt (deriv T)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv T) t)).restrictScalars ℝ) t :=
    hT.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hA : HasFDerivAt A ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv T) t)).restrictScalars ℝ)) t :=
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).hasFDerivAt.comp t hT2
  have hG := hc.clm_comp hA
  rw [hfd.fderiv_eq, hG.fderiv]
  simp [hAdef, mul_comm]
  ring
end GroundTheory.Heights₂.Heights.LowerBoundFree
