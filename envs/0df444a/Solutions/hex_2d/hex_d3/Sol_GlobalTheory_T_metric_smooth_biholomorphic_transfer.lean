-- Prove2me | solution 1 for GlobalTheory.T.metric_smooth_biholomorphic_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:41.936246+00:00
-- url     : https://prove2.me/submissions/dd6e1d35-b1c0-46c0-968d-376028541946

import Mathlib
import Definitions.hex_84.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricSmoothBiholomorphicTransfer
import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricSmoothBiholomorphicTransferStatement
import Theorems.hex_31.hex_cc.Thm_GlobalTheory_metric_pullback_contDiffOn
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (U U' : Set (ReciprocityTheory.L2DbarEstimates.V d)) (τ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (b b' : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ), IsOpen U → DifferentiableOn ℂ τ U → Set.MapsTo τ U U' → (∀ k l, ContDiffOn ℝ ∞ (fun v => b' v k l) U') → (∀ v ∈ U, ∀ ξ ζ : ReciprocityTheory.L2DbarEstimates.V d, (ξ.ofLp ᵥ* b v) ⬝ᵥ star ζ.ofLp = ((fderiv ℂ τ v ξ).ofLp ᵥ* b' (τ v)) ⬝ᵥ star (fderiv ℂ τ v ζ).ofLp) → ∀ k l, ContDiffOn ℝ ∞ (fun v => b v k l) U := by
  first | exact @GlobalTheory.metric_pullback_contDiffOn | exact GlobalTheory.metric_pullback_contDiffOn | (intros; apply GlobalTheory.metric_pullback_contDiffOn <;> assumption)
end _root_.GlobalTheory.T
