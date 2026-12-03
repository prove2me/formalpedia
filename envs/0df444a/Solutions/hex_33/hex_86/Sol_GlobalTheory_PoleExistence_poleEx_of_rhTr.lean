-- Prove2me | solution 1 for GlobalTheory.PoleExistence.poleEx_of_rhTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:33:09.040833+00:00
-- url     : https://prove2.me/submissions/631d7658-ce66-4ed6-9546-59d5337451b6

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_f8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSmoothStepSharpSlope
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Theorems.hex_57.hex_31.Thm_GlobalTheory_PoleExistence_poleFn_eq
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_PoleExistence_poleFn_inv
import Theorems.hex_23.hex_be.Thm_GlobalTheory_PoleExistence_poleFn_local
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_MajInv_lact_mem_dom
import Theorems.hex_de.hex_57.Thm_GlobalTheory_Up_FreeBall_of_le
import Theorems.hex_e0.hex_23.Thm_GlobalTheory_exists_cutoff_log_sharp
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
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
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fc.hex_2e.Thm_ReciprocityTheory_L2DbarEstimates_H_leviChain
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_fb.hex_84.Thm_ReciprocityTheory_L2DbarEstimates_leviChain
import Theorems.hex_3f.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_leviV_congr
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PoleExistence
open GlobalTheory.Up GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PoleExistence
theorem _root_.solution (hT : RhTr (E := E)) : PoleEx (E := E) := by
  intro r X G x0 ρ0 θ h0 hρ0 hθ hG
  obtain ⟨ε, C, hε, hερ, H⟩ := GlobalTheory.exists_cutoff_log_sharp ρ0 θ hρ0 hθ
  set D : ℝ := ((dimX X : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  refine ⟨ε, D * C, hε, hερ, fun δ hδ hδ1 => ?_⟩
  obtain ⟨g, hgs, hg0, hgd, hgu, hgl⟩ := H δ hδ hδ1
  have hk0 : ∀ u, ρ0 - ε ≤ u → D * g u = 0 := fun u hu => by rw [hg0 u hu, mul_zero]
  have hks : ∀ u, 0 ≤ u → ContDiffAt ℝ ∞ (fun u => D * g u) u := fun u hu =>
    contDiffAt_const.mul (hgs.contDiffAt (Ioi_mem_nhds (by linarith)))
  have hone : ∀ x ∈ X.dom, rhX X x0 x ≤ ε →
      poleFn X G x0 ρ0 (fun u => D * g u) x = D * g (rhX X x0 x) := fun x hx hle => by
    rw [poleFn_eq hG hx G.one_mem (by rw [FundSetPf.lact_one]; linarith), FundSetPf.lact_one]
  refine ⟨poleFn X G x0 ρ0 fun u => D * g u, fun γ hγ x hx b hb => poleFn_inv hG hγ hx hb,
    fun x hx => ?_, fun x1 h1 => ⟨fun z hz => ?_, fun z hz ξ => ?_⟩, fun x hx hle => ?_,
    fun x hx ha hle => ?_⟩
  · unfold poleFn
    split_ifs with hex
    · exact mul_nonpos_of_nonneg_of_nonpos hD0 (hgd _ (rhX_nonneg h0
        (MajInv.lact_mem_dom X (hG.isUStab hex.choose_spec.1) hx))).1
    · exact le_rfl
  · have hO := (OntoB.isOpen_OmF X x1).mem_nhds hz
    refine ContDiffAt.contDiffWithinAt ?_
    rcases poleFn_local h0 hG (sub_lt_self ρ0 hε) hk0 hz with ⟨x2, h2, he⟩ | he
    · obtain ⟨hs, hp⟩ := hT r X x1 x2 h1 h2
      exact (ContDiffAt.comp z (g := fun u => D * g u) (hks _ (hp z hz).1)
        (hs.contDiffAt hO)).congr_of_eventuallyEq he
    · exact contDiffAt_const.congr_of_eventuallyEq he
  · have hO := (OntoB.isOpen_OmF X x1).mem_nhds hz
    have hL := leviRh_nonneg h1 hz ξ
    have hκ : 0 ≤ θ / ρ0 := by positivity
    unfold leviO leviM
    rcases poleFn_local h0 hG (sub_lt_self ρ0 hε) hk0 hz with ⟨x2, h2, he⟩ | he
    · obtain ⟨hs, hp⟩ := hT r X x1 x2 h1 h2
      obtain ⟨hf0, hp⟩ := hp z hz
      obtain ⟨hl, hgr⟩ := hp ξ
      unfold leviO leviM at hl
      refine le_trans ?_ (congrArg Complex.re (leviV_congr (he.fun_comp fun t : ℝ => (t : ℂ)) ξ)).ge
      have h2i : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))
      have hch := ReciprocityTheory.L2DbarEstimates.H.leviChain (nd X) (fun u => D * g u) (fun w => rhX X x2 (cpt X x1 w)) z ξ
        ((hs.contDiffAt hO).of_le h2i) ((hks _ hf0).of_le h2i)
      simp only [deriv_const_mul_field'] at hch
      have hch' := congrArg Complex.re hch
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re, hl] at hch'
      refine le_trans ?_ (le_of_eq hch'.symm)
      obtain ⟨-, hd1, hd2⟩ := hgd _ hf0
      have hn := Complex.normSq_nonneg (∑ j, wd (nd X) j (fun w => ((rhX X x2 (cpt X x1 w) : ℝ) : ℂ)) z * ξ j)
      generalize Complex.normSq _ = N at hn hgr ⊢
      generalize deriv (deriv g) (rhX X x2 (cpt X x1 z)) = g2 at hd2 ⊢
      generalize deriv g (rhX X x2 (cpt X x1 z)) = g1 at hd1 hd2 ⊢
      generalize rhX X x2 (cpt X x1 z) = f at hf0 hgr hd2
      generalize leviRh X x1 z ξ = L at hL hgr ⊢
      have key : -(θ / ρ0 * L) ≤ g1 * L + g2 * N := by
        rcases le_total 0 g2 with h | h
        · nlinarith [mul_nonneg hd1 hL, mul_nonneg h hn, mul_nonneg hκ hL]
        · nlinarith [mul_le_mul_of_nonneg_right hd2 hL, mul_le_mul_of_nonpos_left hgr h]
      have := mul_le_mul_of_nonneg_left key hD0
      calc _ = D * -(θ / ρ0 * L) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · refine le_trans ?_ (congrArg Complex.re (leviV_congr (he.fun_comp fun t : ℝ => (t : ℂ)) ξ)).ge
      have e1 : ∀ k, wdb (nd X) k (fun _ => (0 : ℂ)) = fun _ => 0 := fun k => by
        funext y; simp [wdb]
      have e : (leviV (nd X) ((fun t : ℝ => (t : ℂ)) ∘ fun _ => 0) z ξ).re = 0 := by
        simp [leviV, Function.comp_def, e1, wd]
      rw [e]
      exact neg_nonpos.2 (mul_nonneg (by positivity) hL)
  · rw [hone x hx hle, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hgu _ (rhX_nonneg h0 hx) hle) hD0
  · rw [hone x hx hle, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hgl _ ha) hD0
end GlobalTheory.PoleExistence
