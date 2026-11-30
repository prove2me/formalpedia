-- Prove2me | solution 1 for GlobalTheory.AdaptedChart.rescale_target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:20.633141+00:00
-- url     : https://prove2.me/submissions/67ea3c44-d5d3-459c-90e3-4433a5946075

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_AdaptedChart_aff_symm_apply
import Theorems.hex_b1.hex_76.Thm_GlobalTheory_AdaptedChart_mem_ball_aff
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.AdaptedChart
theorem _root_.solution (ψ : OpenPartialHomeomorph Y (Fin D → ℂ)) (c : Fin D → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hsub : ball c δ ⊆ ψ.target) : (rescale ψ c δ hδ.ne').target = ball 0 1 := by
  ext w
  have : w ∈ (rescale ψ c δ hδ.ne').target ↔ (δ : ℂ) • w + c ∈ ψ.target ∧ w ∈ ball 0 1 := by
    simp [rescale, aff_symm_apply]
  rw [this]
  refine ⟨fun h => h.2, fun h => ⟨hsub ?_, h⟩⟩
  have hw : (δ : ℂ)⁻¹ • (((δ : ℂ) • w + c) - c) = w := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hδ.ne'), one_smul]
  rw [← mem_ball_aff hδ, hw]; exact h
end GlobalTheory.AdaptedChart
