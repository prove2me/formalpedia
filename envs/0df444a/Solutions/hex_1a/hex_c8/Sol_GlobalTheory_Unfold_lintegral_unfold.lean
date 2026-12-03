-- Prove2me | solution 1 for GlobalTheory.Unfold.lintegral_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:02.599334+00:00
-- url     : https://prove2.me/submissions/1c0a8567-4d2c-4ece-8127-493b46e54b95

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Theorems.hex_f0.hex_6d.Thm_GlobalTheory_Unfold_continuous_lact
import Theorems.hex_b4.hex_cc.Thm_GlobalTheory_Unfold_measurableSet_satFrames
import Theorems.hex_e1.hex_8d.Thm_GlobalTheory_Unfold_rmul_mem_satFrames_iff
import Theorems.hex_af.hex_fb.Thm_GlobalTheory_Unfold_cpt_mem_satFrames_iff
import Theorems.hex_fb.hex_29.Thm_GlobalTheory_Unfold_cpt_lact
import Theorems.hex_3d.hex_0e.Thm_GlobalTheory_Unfold_isOrth_lact
import Theorems.hex_b3.hex_22.Thm_GlobalTheory_Unfold_muF_lact
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_Unfold_unique_translate
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_b4.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_countable_GL
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Unfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.Unfold
theorem _root_.solution (hM : MeasInvStatement (E := E)) (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r)
    (ho : IsOrth X x0) (FF : Set (V (nd X))) (hF : IsFundSet X x0 FF) (ψ : Frame X.Ψ r → ℝ≥0∞)
    (hψ : Measurable ψ) (hB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ (rmul x b) = ψ x) :
    ∫⁻ z, ψ (cpt X x0 z) ∂muF X x0 =
      ∫⁻ z in FF, ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) ∂muF X x0 := by
  classical
  have := FundSetPf.countable_GL (E := E) (r := r)
  have hS := measurableSet_satFrames X ho hF.1 hF.2.1
  have hc : Measurable (cpt X x0) := (FundSetPf.cont_cpt X x0).measurable
  let φ : X.Γ → Frame X.Ψ r → ℝ≥0∞ := fun γ =>
    ((fun x => lact (γ.1)⁻¹ x) ⁻¹' satFrames X x0 FF).indicator ψ
  have hφm : ∀ γ, Measurable (φ γ) := fun γ =>
    hψ.indicator ((continuous_lact X _).measurable hS)
  have hφB : ∀ γ, ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ γ (rmul x b) = φ γ x := by
    intro γ x hx b hb
    simp only [φ, Set.indicator, Set.mem_preimage, FundSetPf.lact_rmul,
      rmul_mem_satFrames_iff X x0 FF _ hb, hB x hx b hb]
  have h1 : ∀ᵐ z ∂muF X x0, ψ (cpt X x0 z) = ∑' γ : X.Γ, φ γ (cpt X x0 z) := by
    filter_upwards [hF.2.2.2] with z hz
    obtain ⟨z', hz', γ, hγ, b, hb, h⟩ := hz
    have hm : lact γ⁻¹ (cpt X x0 z) ∈ satFrames X x0 FF :=
      ⟨z', hz', b, hb, by rw [h, FundSetPf.lact_inv]⟩
    rw [tsum_eq_single (⟨γ, hγ⟩ : X.Γ)]
    · exact (Set.indicator_of_mem (s := (fun x => lact γ⁻¹ x) ⁻¹' satFrames X x0 FF) hm ψ).symm
    · intro γ' hne
      refine Set.indicator_of_notMem (fun hm' => hne ?_) ψ
      exact Subtype.ext (unique_translate X hF γ'.2 hγ hm' hm)
  rw [lintegral_congr_ae h1,
    lintegral_tsum (f := fun γ z => φ γ (cpt X x0 z)) fun γ => ((hφm γ).comp hc).aemeasurable,
    lintegral_tsum (f := fun (γ : X.Γ) z => ψ (lact γ.1 (cpt X x0 z))) fun γ : X.Γ =>
      ((hψ.comp (continuous_lact X γ.1).measurable).comp hc).aemeasurable]
  refine tsum_congr fun γ => ?_
  rw [hM r X x0 (lact γ.1 x0) ho (isOrth_lact X ho γ.2) (φ γ) (hφm γ) (hφB γ), muF_lact X x0 γ.2,
    ← lintegral_indicator hF.1]
  refine lintegral_congr fun z => ?_
  simp only [φ, Set.indicator, Set.mem_preimage, cpt_lact, FundSetPf.lact_inv,
    cpt_mem_satFrames_iff X ho]
end GlobalTheory.Unfold
