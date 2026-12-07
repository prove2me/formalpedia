-- Prove2me | solution 2 for GlobalTheory.PeakOrbit.vanish_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:33.593879+00:00
-- url     : https://prove2.me/submissions/b79cb730-49c8-49c7-9677-f31745890923

import Mathlib
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
import Definitions.hex_08.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_VanishAtSStatementPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_e7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeakExtensionVanishOtherOrbitPoints
import Theorems.hex_3e.hex_53.Thm_GlobalTheory_PeakOrbit_rank_pos
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_PeakOrbit_isOrth_translate
import Theorems.hex_91.hex_79.Thm_GlobalTheory_PeakOrbit_testFn_dom
import Theorems.hex_44.hex_ce.Thm_GlobalTheory_PeakOrbit_testFn_meas
import Theorems.hex_2d.hex_ed.Thm_GlobalTheory_PeakOrbit_testFn_rmul
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_0a.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_Nset_sat
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e0.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_binv_mem
import Theorems.hex_09.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_comp_cpt_diffOn
import Theorems.hex_cb.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_lact
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_38.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_densF_pos
import Theorems.hex_49.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_idF_mem
import Theorems.hex_99.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_isOpen_dom
import Theorems.hex_d0.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_logDens_cdAt
import Theorems.hex_f9.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_muF_lintegral
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_cb.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rmul_binv
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rmul_idF
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
import Theorems.hex_29.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_crit_div
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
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
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
  Topology Filter Metric
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.PeakOrbit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PeakOrbit
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (x : Frame X.Ψ r), IsOrth X x → 0 < nd X →
    ∀ (Ψ : Frame X.Ψ r → ℝ≥0∞), Measurable Ψ → (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Ψ (rmul y b) = Ψ y) →
    (∀ γ ∈ X.Γ, ∀ y ∈ X.dom, Ψ (lact γ y) = Ψ y) → ∀ (c ρ' : ℝ), 0 < c → 0 < ρ' →
    (∀ w ∈ Metric.ball (0 : V (nd X)) ρ',
      ENNReal.ofReal (c * ‖w‖ ^ (-(2 * (nd X : ℝ)))) ≤ Ψ (cpt X x w)) →
    (∀ γ ∈ X.Γ, ∀ z z' : V (nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → ‖z'‖ ≤ 1 / (100 * (r : ℝ) ^ 2) →
      ∀ b ∈ Bor X.Ψ r, lact γ (cpt X x z) = rmul (cpt X x z') b → γ = 1) →
    ∀ (F0 F : V (nd X) → ℂ), (∀ z, 1 / (100 * (r : ℝ) ^ 2) < ‖z‖ → F0 z = 0) →
    DifferentiableOn ℂ F (OmF X x) →
    ∫⁻ z, ENNReal.ofReal (‖F0 z - F z‖ ^ 2 * Real.exp (-phla X la (cpt X x z))) * Ψ (cpt X x z)
      ∂muF X x < ⊤ →
    ∀ P : Frame X.Ψ r → ℂ, IsBEq X la P → (∀ z ∈ OmF X x, P (cpt X x z) = F z) →
    ∀ γ ∈ X.Γ, γ ≠ 1 → P (lact γ x) = 0 := by
  intro E _ _ _ r X la x ho hn Ψ hΨm hΨB hΨΓ c ρ' hc hρ' hlow hinj F0 F hF0 _ hI P hP hPF γ hγ hγ1
  by_contra hne
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (rank_pos X hn)
  have hR : (0 : ℝ) < 1 / (100 * (r : ℝ) ^ 2) := by positivity
  set x1 := lact γ x with hx1def
  have ho1 : IsOrth X x1 := isOrth_translate X hγ ho
  have h01 := IW.zero_mem_OmF X x1 ho1
  have hO1 := (ExF.isOpen_OmF X x1).mem_nhds h01
  have hO := (ExF.isOpen_OmF X x).mem_nhds (IW.zero_mem_OmF X x ho)

  set h : V (nd X) → ℝ := fun w => Real.exp (Real.log (densF X x1 w) - phla X la (cpt X x1 w)) *
    ‖P (cpt X x1 w)‖ ^ 2 with hh
  have hcont : ContinuousAt h 0 :=
    (Real.continuous_exp.continuousAt.comp (((IW.logDens_cdAt X x1 h01).sub
      (IW.phla_cpt_cdAt X x1 h01 la)).continuousAt)).mul
      (((IW.comp_cpt_diffOn X hP.1 x1).continuousOn.continuousAt hO1).norm.pow 2)
  have hh0 : 0 < h 0 := by
    simp only [hh, IW.cpt_zero]
    exact mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.2 hne) 2)
  have hev : ∀ᶠ w in 𝓝 (0 : V (nd X)), h 0 / 2 < h w :=
    hcont.eventually (lt_mem_nhds (by linarith))
  have hall : ∀ᶠ w in 𝓝 (0 : V (nd X)), h 0 / 2 < h w ∧ w ∈ OmF X x1 ∧ w ∈ OmF X x ∧
      w ∈ ball (0 : V (nd X)) ρ' ∧ w ∈ ball (0 : V (nd X)) (1 / (100 * (r : ℝ) ^ 2)) := by
    filter_upwards [hev, hO1, hO, ball_mem_nhds 0 hρ', ball_mem_nhds 0 hR] with w a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 hall
  obtain ⟨Δ, zOf, bOf, hΔd, -, hzOf, -, hdec, hlast⟩ := lu_holds (E := E) r X x1 ho1
  have hG : IsOpen {y | y ∈ X.dom ∧ Δ y ≠ 0} :=
    hΔd.continuous.continuousOn.isOpen_inter_preimage (IW.isOpen_dom X) isOpen_compl_singleton
  have hNo : IsOpen (IW.Nset X Δ zOf ρ) := hzOf.continuousOn.isOpen_inter_preimage hG isOpen_ball
  have hN1 : ∀ w ∈ ball (0 : V (nd X)) ρ, cpt X x1 w ∈ IW.Nset X Δ zOf ρ := by
    intro w hw
    have hwO := (hsub hw).2.1
    obtain ⟨h1, h2, -⟩ := hlast w hwO (IW.idF X) (IW.idF_mem X)
    rw [IW.rmul_idF] at h1 h2
    exact ⟨⟨hwO, h1⟩, by simp only [Set.mem_preimage]; rw [h2]; exact hw⟩
  have hN2 : ∀ z, cpt X x z ∈ IW.Nset X Δ zOf ρ → z ∈ OmF X x ∧ F0 z = 0 := by
    intro z hzN
    obtain ⟨⟨hzd, hΔz⟩, hzb⟩ := hzN
    refine ⟨hzd, hF0 z (lt_of_not_ge fun hz => hγ1 ?_)⟩
    obtain ⟨-, hbO, hd⟩ := hdec _ hzd hΔz
    have e := IW.rmul_binv X (cpt X x1 (zOf (cpt X x z))) hbO
    rw [← hd, hx1def, IW.cpt_lact] at e
    have hw := (hsub hzb).2.2.2.2
    rw [mem_ball, dist_zero_right] at hw
    exact hinj γ hγ _ z hw.le hz _ (IW.binv_mem X hbO) e.symm
  have hφm : Measurable ((IW.Nset X Δ zOf ρ).indicator (testFn X la P Ψ)) :=
    (testFn_meas X la hP.1.continuousOn hΨm).indicator hNo.measurableSet
  have hφinv : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r,
      (IW.Nset X Δ zOf ρ).indicator (testFn X la P Ψ) (rmul y b) =
        (IW.Nset X Δ zOf ρ).indicator (testFn X la P Ψ) y := by
    intro y hy b hb
    by_cases hyN : y ∈ IW.Nset X Δ zOf ρ
    · rw [Set.indicator_of_mem hyN,
        Set.indicator_of_mem ((IW.Nset_sat X x1 hdec hlast ρ hy hb).2 hyN),
        testFn_rmul X hP hΨB hy hb]
    · rw [Set.indicator_of_notMem hyN, Set.indicator_of_notMem
        (fun h => hyN ((IW.Nset_sat X x1 hdec hlast ρ hy hb).1 h))]
  have hMI := measInv_holds (E := E) r X x x1 ho ho1 _ hφm hφinv
  have hL : ∫⁻ z, (IW.Nset X Δ zOf ρ).indicator (testFn X la P Ψ) (cpt X x z) ∂muF X x < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hI
    by_cases hzN : cpt X x z ∈ IW.Nset X Δ zOf ρ
    · obtain ⟨hz, hz0⟩ := hN2 z hzN
      have hzd : cpt X x z ∈ X.dom := hz
      rw [Set.indicator_of_mem hzN, testFn_dom X la P Ψ hzd, hPF z hz, hz0, zero_sub, norm_neg]
    · rw [Set.indicator_of_notMem hzN]; exact zero_le
  have hk : 0 < h 0 / 2 * c := by positivity
  have hpt : ∀ w ∈ ball (0 : V (nd X)) ρ, ENNReal.ofReal (h 0 / 2 * c) *
      ENNReal.ofReal (‖w‖ ^ (-2 * (nd X : ℝ))) ≤
      ENNReal.ofReal (densF X x1 w) * (IW.Nset X Δ zOf ρ).indicator (testFn X la P Ψ) (cpt X x1 w) := by
    intro w hw
    obtain ⟨h1, hw1, hw0, hwρ, -⟩ := hsub hw
    have hd := IW.densF_pos X x1 hw1
    have hwd : cpt X x1 w ∈ X.dom := hw1
    have hΨw : Ψ (cpt X x1 w) = Ψ (cpt X x w) := by
      rw [hx1def, IW.cpt_lact]; exact hΨΓ γ hγ _ hw0
    have hval : h w = densF X x1 w * (‖P (cpt X x1 w)‖ ^ 2 * Real.exp (-phla X la (cpt X x1 w))) := by
      simp only [hh]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hd]
      ring
    rw [Set.indicator_of_mem (hN1 w hw), testFn_dom X la P Ψ hwd, hΨw, ← mul_assoc,
      ← ENNReal.ofReal_mul hd.le, ← hval, ← ENNReal.ofReal_mul hk.le, mul_assoc,
      ENNReal.ofReal_mul (by positivity), neg_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h1.le) (hlow w hwρ)
  have hR1 : ENNReal.ofReal (h 0 / 2 * c) *
      ∫⁻ w in ball (0 : V (nd X)) ρ, ENNReal.ofReal (‖w‖ ^ (-2 * (nd X : ℝ))) ≤
      ∫⁻ w, (IW.Nset X Δ zOf ρ).indicator (testFn X la P Ψ) (cpt X x1 w) ∂muF X x1 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, IW.muF_lintegral]
    exact (setLIntegral_mono' measurableSet_ball hpt).trans
      (lintegral_mono_set fun w hw => (hsub hw).2.1)
  rw [VanishPf.crit_div hn hρ, ENNReal.mul_top (ENNReal.ofReal_pos.2 hk).ne', ← hMI] at hR1
  exact absurd (hR1.trans_lt hL) (lt_irrefl _)
end GlobalTheory.PeakOrbit
