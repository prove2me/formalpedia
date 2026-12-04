-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FSM.fundSetMeasStatement_of_isCMField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:07:49.707141+00:00
-- url     : https://prove2.me/submissions/94c39619-a7f0-4bf9-84da-87b79e5b5532

import Definitions.hex_d8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_57.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStartPf
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasPf
import Theorems.hex_31.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FSM_atMostOnce
import Theorems.hex_24.hex_b5.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_countable___ab97de32dd45
import Theorems.hex_09.hex_10.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_rmul__da3d10a12e1f
import Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_ae_OmF
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_62.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_cpt
import Theorems.hex_d3.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_lact
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_55.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_lact
import Theorems.hex_c6.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_mem_S
import Theorems.hex_20.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_isOrth_lact
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_lact
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_0a.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_meas_S
import Theorems.hex_37.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_muF_lact
import Theorems.hex_0a.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_rmul_mem_S
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FSM
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FSM
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] :
    FundSetMeasStatement (E := E) := by
  intro r X x0 FF ho hFF ⟨x1, ho1, CechHodgeFiltration, hFF1, hfin⟩
  classical
  have := KU.countable_Γ X
  have hM := measInv_holds (E := E)
  have hS : MeasurableSet (KU.Sset X x0 FF) := KU.meas_S X ho hFF.1
  have hS1 : MeasurableSet (KU.Sset X x1 CechHodgeFiltration) := KU.meas_S X ho1 hFF1.1
  have hcpt0 := (KU.cont_cpt X x0).measurable
  have hcpt1 := (KU.cont_cpt X x1).measurable

  set Bad : Set (Frame X.Ψ r) := ⋂ γ : X.Γ, (lact γ.1⁻¹ ⁻¹' KU.Sset X x1 CechHodgeFiltration)ᶜ with hBaddef
  have hBad : MeasurableSet Bad :=
    MeasurableSet.iInter fun γ => ((KU.cont_lact X γ.1⁻¹).measurable hS1).compl
  have hBadB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r,
      Bad.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (rmul x b) = Bad.indicator 1 x := by
    intro x _ b hb
    have e : rmul x b ∈ Bad ↔ x ∈ Bad := by
      simp only [hBaddef, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage, KU.lact_rmul',
        KU.rmul_mem_S X hb]
    by_cases h : x ∈ Bad
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.mpr h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (e.mp h'))]
  have h1 : ∫⁻ z, Bad.indicator 1 (cpt X x1 z) ∂muF X x1 = 0 := by
    have hm : Measurable fun z => Bad.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (cpt X x1 z) :=
      (measurable_one.indicator hBad).comp hcpt1
    rw [lintegral_eq_zero_iff hm]
    filter_upwards [KU.cover X hFF1] with z ⟨γ, hγ, hSz⟩
    have : cpt X x1 z ∉ Bad := fun h => (Set.mem_iInter.mp h ⟨γ, hγ⟩) hSz
    simp [Set.indicator_of_notMem this]
  have h0 : ∫⁻ z, Bad.indicator 1 (cpt X x0 z) ∂muF X x0 = 0 := by
    rw [hM r X x0 x1 ho ho1 _ (measurable_one.indicator hBad) hBadB]; exact h1
  have hcov : ∀ᵐ z ∂muF X x0, cpt X x0 z ∉ Bad := by
    have hm : Measurable fun z => Bad.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (cpt X x0 z) :=
      (measurable_one.indicator hBad).comp hcpt0
    have := (lintegral_eq_zero_iff hm).mp h0
    filter_upwards [this] with z hz hb
    simp [Set.indicator_of_mem hb] at hz

  let H : X.Γ → Frame X.Ψ r → ℝ≥0∞ := fun γ y =>
    (KU.Sset X x0 FF).indicator 1 y * (lact γ.1⁻¹ ⁻¹' KU.Sset X x1 CechHodgeFiltration).indicator 1 y
  have hHm : ∀ γ, Measurable (H γ) := fun γ =>
    (measurable_one.indicator hS).mul (measurable_one.indicator ((KU.cont_lact X γ.1⁻¹).measurable hS1))
  have hHB : ∀ γ, ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, H γ (rmul x b) = H γ x := by
    intro γ x _ b hb
    have e1 : rmul x b ∈ KU.Sset X x0 FF ↔ x ∈ KU.Sset X x0 FF := KU.rmul_mem_S X hb
    have e2 : rmul x b ∈ lact γ.1⁻¹ ⁻¹' KU.Sset X x1 CechHodgeFiltration ↔ x ∈ lact γ.1⁻¹ ⁻¹' KU.Sset X x1 CechHodgeFiltration := by
      simp only [Set.mem_preimage, KU.lact_rmul', KU.rmul_mem_S X hb]
    simp only [H, Set.indicator_apply, e1, e2, Pi.one_apply]
  have step1 : muF X x0 FF = ∫⁻ z, (KU.Sset X x0 FF).indicator 1 (cpt X x0 z) ∂muF X x0 := by
    rw [← lintegral_indicator_one hFF.1]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ FF
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((KU.cpt_mem_S X ho z).mpr hz)]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz ((KU.cpt_mem_S X ho z).mp h))]
  have step2 : ∫⁻ z, (KU.Sset X x0 FF).indicator 1 (cpt X x0 z) ∂muF X x0 ≤
      ∫⁻ z, ∑' γ : X.Γ, H γ (cpt X x0 z) ∂muF X x0 := by
    refine lintegral_mono_ae (hcov.mono fun z hz => ?_)
    by_cases hS0 : cpt X x0 z ∈ KU.Sset X x0 FF
    · have : ∃ γ : X.Γ, cpt X x0 z ∈ lact γ.1⁻¹ ⁻¹' KU.Sset X x1 CechHodgeFiltration := by
        by_contra hn
        push_neg at hn
        exact hz (Set.mem_iInter.mpr fun γ => hn γ)
      obtain ⟨γ, hγ⟩ := this
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum γ)
      simp only [H, Set.indicator_of_mem hS0, Set.indicator_of_mem hγ, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hS0]; exact bot_le
  have step3 : ∫⁻ z, ∑' γ : X.Γ, H γ (cpt X x0 z) ∂muF X x0 = ∑' γ : X.Γ, ∫⁻ z, H γ (cpt X x0 z) ∂muF X x0 :=
    lintegral_tsum fun γ => ((hHm γ).comp hcpt0).aemeasurable
  have hae1 : ∀ᵐ z ∂muF X x1, z ∈ OmF X x1 := ExtFPf.ae_OmF (X := X) (x0 := x1)
  have step4 : ∀ γ : X.Γ, ∫⁻ z, H γ (cpt X x0 z) ∂muF X x0 =
      ∫⁻ z, CechHodgeFiltration.indicator (fun z => (KU.Sset X x0 FF).indicator (1 : Frame X.Ψ r → ℝ≥0∞)
        (lact γ.1 (cpt X x1 z))) z ∂muF X x1 := by
    intro γ
    rw [hM r X x0 (lact γ.1 x1) ho (KU.isOrth_lact X γ.2 ho1) (H γ) (hHm γ) (hHB γ), KU.muF_lact X γ.2]
    refine lintegral_congr fun z => ?_
    rw [KU.cpt_lact]
    simp only [H]
    have e : lact γ.1 (cpt X x1 z) ∈ lact γ.1⁻¹ ⁻¹' KU.Sset X x1 CechHodgeFiltration ↔ z ∈ CechHodgeFiltration := by
      rw [Set.mem_preimage, KU.lact_lact, inv_mul_cancel, KU.lact_one, KU.cpt_mem_S X ho1]
    by_cases hz : z ∈ CechHodgeFiltration
    · rw [Set.indicator_of_mem (e.mpr hz), Set.indicator_of_mem hz, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (fun h => hz (e.mp h)), Set.indicator_of_notMem hz, mul_zero]
  have hI : ∀ γ : X.Γ, Measurable fun z => CechHodgeFiltration.indicator (fun z => (KU.Sset X x0 FF).indicator
      (1 : Frame X.Ψ r → ℝ≥0∞) (lact γ.1 (cpt X x1 z))) z := fun γ =>
    ((measurable_one.indicator hS).comp ((KU.cont_lact X γ.1).comp (KU.cont_cpt X x1)).measurable).indicator hFF1.1
  have step5 : ∑' γ : X.Γ, ∫⁻ z, CechHodgeFiltration.indicator (fun z => (KU.Sset X x0 FF).indicator (1 : Frame X.Ψ r → ℝ≥0∞)
      (lact γ.1 (cpt X x1 z))) z ∂muF X x1 ≤ muF X x1 CechHodgeFiltration := by
    rw [← lintegral_tsum fun γ => (hI γ).aemeasurable, ← lintegral_indicator_one hFF1.1]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ CechHodgeFiltration
    · simp only [Set.indicator_of_mem hz, Pi.one_apply]
      exact FSM.atMostOnce X ho hFF _
    · simp [Set.indicator_of_notMem hz]
  calc muF X x0 FF = _ := step1
    _ ≤ _ := step2
    _ = _ := step3
    _ = _ := tsum_congr step4
    _ ≤ muF X x1 CechHodgeFiltration := step5
    _ < ⊤ := hfin
end ReciprocityTheory.ChartRestriction.G.AR.Up.FSM
