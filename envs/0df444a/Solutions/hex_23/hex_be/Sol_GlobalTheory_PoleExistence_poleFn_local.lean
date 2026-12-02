-- Prove2me | solution 1 for GlobalTheory.PoleExistence.poleFn_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:31:06.943253+00:00
-- url     : https://prove2.me/submissions/892908fe-385e-430c-a0f0-668996d88e01

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_f8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSmoothStepSharpSlope
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Theorems.hex_10.hex_03.Thm_GlobalTheory_PoleExistence_rhX_lower
import Theorems.hex_57.hex_31.Thm_GlobalTheory_PoleExistence_poleFn_eq
import Theorems.hex_d3.hex_39.Thm_GlobalTheory_PoleExistence_poleFn_eq_zero
import Theorems.hex_f9.hex_29.Thm_GlobalTheory_Up_continuousOn_rhX
import Theorems.hex_eb.hex_5f.Thm_GlobalTheory_Up_isOrth_lact_of_isUStab
import Theorems.hex_23.hex_71.Thm_GlobalTheory_Up_rhX_lact
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PoleExistence
open GlobalTheory.Up GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} {X : Data E r} {G : Subgroup (GL (Fin r) E)} {x0 x : Frame X.Ψ r} {ρ0 : ℝ} {k : ℝ → ℝ}
namespace GlobalTheory.PoleExistence
theorem _root_.solution (h0 : IsOrth X x0) (hG : FreeBall X G x0 ρ0) {a : ℝ} (ha : a < ρ0)
    (hk : ∀ u, a ≤ u → k u = 0) {x1 : Frame X.Ψ r} {z : V (nd X)} (hz : z ∈ OmF X x1) :
    (∃ x2, IsOrth X x2 ∧
      (fun w => poleFn X G x0 ρ0 k (cpt X x1 w)) =ᶠ[𝓝 z] fun w => k (rhX X x2 (cpt X x1 w))) ∨
    (fun w => poleFn X G x0 ρ0 k (cpt X x1 w)) =ᶠ[𝓝 z] fun _ => 0 := by
  have hO := (OntoB.isOpen_OmF X x1).mem_nhds hz
  have hc : Continuous (cpt X x1) := FundSetPf.cont_cpt X x1
  have horth : ∀ γ ∈ G, IsOrth X (lact γ⁻¹ x0) := fun γ hγ =>
    isOrth_lact_of_isUStab (hG.isUStab (G.inv_mem hγ)) h0
  by_cases hex : ∃ g, g ∈ G ∧ rhX X x0 (lact g (cpt X x1 z)) < ρ0
  · obtain ⟨g, hg, h⟩ := hex
    refine Or.inl ⟨_, horth g hg, ?_⟩
    rw [rhX_lact (hG.isUStab hg)] at h
    have hca : ContinuousAt (fun w => rhX X (lact g⁻¹ x0) (cpt X x1 w)) z :=
      ((continuousOn_rhX (horth g hg)).comp hc.continuousOn fun w hw => hw).continuousAt hO
    filter_upwards [hO, hca.eventually (gt_mem_nhds h)] with w hw hlt
    rw [poleFn_eq hG hw hg (by rwa [rhX_lact (hG.isUStab hg)]), rhX_lact (hG.isUStab hg)]
  · refine Or.inr ?_
    filter_upwards [hO, hc.continuousAt.eventually (rhX_lower X (show cpt X x1 z ∈ X.dom from hz)
      (sub_pos.2 ha))] with w hw hlow
    refine poleFn_eq_zero hk fun γ hγ => ?_
    have h1 := hlow hw _ (horth γ hγ)
    have h2 : ρ0 ≤ rhX X x0 (lact γ (cpt X x1 z)) := not_lt.1 fun h => hex ⟨γ, hγ, h⟩
    rw [rhX_lact (hG.isUStab hγ)] at h2 ⊢
    linarith
end GlobalTheory.PoleExistence
