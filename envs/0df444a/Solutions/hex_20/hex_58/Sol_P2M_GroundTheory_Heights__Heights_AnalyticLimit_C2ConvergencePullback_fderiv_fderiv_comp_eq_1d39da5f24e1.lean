-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_fderiv_fderiv_comp_eq_1d39da5f24e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:46.84052+00:00
-- url     : https://prove2.me/submissions/bf20c15a-9ceb-4bd6-bbae-8f67e54b1fa8

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
theorem _root_.solution {W : Set X} (hW : IsOpen W) {τ : X → Y}
    (hτ : ∀ y ∈ W, ContDiffAt ℝ 2 τ y) {U : Set Y} (hWU : MapsTo τ W U) {H : Y → ℝ}
    (hH : ∀ z ∈ U, ContDiffAt ℝ 2 H z) {Fh : X → ℝ} (hF : ∀ y ∈ W, Fh y = H (τ y)) {y : X}
    (hy : y ∈ W) :
    fderiv ℝ Fh y = (fderiv ℝ H (τ y)).comp (fderiv ℝ τ y) ∧
    fderiv ℝ (fderiv ℝ Fh) y =
      (compL ℝ X Y ℝ (fderiv ℝ H (τ y))).comp (fderiv ℝ (fderiv ℝ τ) y) +
        ((compL ℝ X Y ℝ).flip (fderiv ℝ τ y)).comp
          ((fderiv ℝ (fderiv ℝ H) (τ y)).comp (fderiv ℝ τ y)) := by
  have h1 : ∀ y' ∈ W, fderiv ℝ Fh y' = (fderiv ℝ H (τ y')).comp (fderiv ℝ τ y') := by
    intro y' hy'
    have heq : Fh =ᶠ[𝓝 y'] H ∘ τ := by
      filter_upwards [hW.mem_nhds hy'] with z hz using hF z hz
    rw [heq.fderiv_eq]
    exact fderiv_comp y' ((hH _ (hWU hy')).differentiableAt (by norm_num))
      ((hτ y' hy').differentiableAt (by norm_num))
  refine ⟨h1 y hy, ?_⟩
  have hev : fderiv ℝ Fh =ᶠ[𝓝 y] fun y' => (fderiv ℝ H (τ y')).comp (fderiv ℝ τ y') := by
    filter_upwards [hW.mem_nhds hy] with z hz using h1 z hz
  have hH' : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (τ y)) (τ y) :=
    (((hH _ (hWU hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hT : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    (((hτ y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasFDerivAt (fun y' => fderiv ℝ H (τ y'))
      ((fderiv ℝ (fderiv ℝ H) (τ y)).comp (fderiv ℝ τ y)) y :=
    hH'.comp y ((hτ y hy).differentiableAt (by norm_num)).hasFDerivAt
  rw [hev.fderiv_eq]
  exact (hc.clm_comp hT).fderiv
end GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
