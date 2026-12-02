-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.flowTermNormDecay.tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:21.143029+00:00
-- url     : https://prove2.me/submissions/b83f6a81-0077-488e-b3af-305479c22e46

import Definitions.hex_d6.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentCoefficientShift
import Definitions.hex_5f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_EmbeddingHermitianPairs
import Definitions.hex_72.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_AdmissibleHermitianColumns
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_ad.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bNormHolds
import Definitions.hex_58.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LogDOfPosBound
import Definitions.hex_a2.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankEqTwoMulHalfDegree
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Theorems.hex_7d.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowTermNormDecay_herm_nsmul
import Theorems.hex_71.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowTermNormDecay_flowMat_nsmul
import Theorems.hex_31.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowTermNormDecay_term_norm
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
import Theorems.hex_fb.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_m3bExp_holds
import Theorems.hex_3e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_FD_moderateCoefficientPositivity_holds
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.flowTermNormDecay
open NumberField Complex Filter
open scoped ComplexConjugate Topology Real
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.FD.flowTermNormDecay
theorem _root_.solution (X : DataX E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : P ∈ X.SS la)
    {z0 : Frame X.Ψ r} (hz0 : z0 ∈ X.dom) {v : Fin r → E} (hv : v ∈ X.L')
    (hvv : herm X.Gm v v = 0) (hv0 : v ≠ 0)
    (hdom : ∀ ζ : ℂ, 0 ≤ ζ.im → X.flow v (fun _ => ζ) z0 ∈ X.dom) (G : ℂ → ℂ)
    (hG : ∀ ζ : ℂ, 0 < ζ.im → G ζ = P (X.flow v (fun _ => ζ) z0)) :
    Tendsto G (comap im atTop) (𝓝 0) := by
  classical
  set n := X.NC with hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast X.NC_pos.ne'
  set ξ : Fin r → E := (n : E) • v with hξdef
  have hξ : X.IsIso ξ := by
    refine ⟨X.NC_sub v hv, ?_, ?_⟩
    · rw [hξdef, herm_nsmul, hvv, mul_zero]
    · exact smul_ne_zero (by exact_mod_cast X.NC_pos.ne') hv0
  have hflow : ∀ ζ : ℂ, X.flow v (fun _ => ζ) z0 = X.flow ξ (fun _ => ζ / (n : ℂ) ^ 2) z0 := by
    intro ζ
    funext τ
    simp only [Data.flow]
    rw [flowMat_nsmul]
    congr 2
    field_simp
  set a : (X.Ψ → ℝ) → ℂ := fun ν => X.fj la ξ ν P z0 with ha
  have hexp : ∀ ζ : ℂ, 0 ≤ ζ.im → HasSum (fun ν : X.Ψ → ℝ =>
      a ν * cexp (4 * π * I * ∑ τ, (ν τ : ℂ) * (ζ / (n : ℂ) ^ 2))) (P (X.flow v (fun _ => ζ) z0)) := by
    intro ζ hζ
    rw [hflow]
    exact m3bExp_holds r X.toData la P hP.1.1 ξ hξ z0 hz0 (fun _ => ζ / (n : ℂ) ^ 2)
      (by rw [← hflow]; exact hdom ζ hζ)
  obtain ⟨C, hC⟩ := hP.1.2
  have hpos := (moderateCoefficientPositivity_holds r X.toData la P C 0 hP.1.1 (fun x hx => by simpa using hC x hx)).1
  have ha0 : a 0 = 0 := hP.2 ξ hξ z0 hz0
  have hS : ∀ ν, a ν ≠ 0 → 0 < ∑ τ, ν τ := by
    intro ν hν
    have hnn : ∀ τ, 0 ≤ ν τ := hpos ξ hξ ν z0 hz0 hν
    have hne : ν ≠ 0 := by
      rintro rfl
      exact hν ha0
    obtain ⟨τ, hτ⟩ : ∃ τ, ν τ ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact Finset.sum_pos' (fun τ _ => hnn τ) ⟨τ, Finset.mem_univ _, lt_of_le_of_ne (hnn τ) (Ne.symm hτ)⟩
  have hsum : Summable fun ν => ‖a ν‖ := by
    have h0 := (hexp 0 (le_refl _)).summable
    simp only [zero_div, mul_zero, Finset.sum_const_zero, Complex.exp_zero, mul_one] at h0
    exact summable_norm_iff.2 h0
  have hab : ∀ ν : X.Ψ → ℝ, Tendsto (fun ζ : ℂ =>
      a ν * cexp (4 * π * I * ∑ τ, (ν τ : ℂ) * (ζ / (n : ℂ) ^ 2))) (comap im atTop) (𝓝 0) := by
    intro ν
    by_cases hν : a ν = 0
    · simp only [hν, zero_mul]
      exact tendsto_const_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [term_norm]
    have hk : 0 < 4 * π * (∑ τ, ν τ) / (n : ℝ) ^ 2 := by
      have := hS ν hν
      have : (0 : ℝ) < n := by exact_mod_cast X.NC_pos
      positivity
    have h1 : Tendsto (fun ζ : ℂ => ζ.im) (comap im atTop) atTop := tendsto_comap
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hk))
    have h3 := h2.const_mul ‖a ν‖
    simpa using h3
  have hbound : ∀ᶠ ζ in comap im atTop, ∀ ν : X.Ψ → ℝ,
      ‖a ν * cexp (4 * π * I * ∑ τ, (ν τ : ℂ) * (ζ / (n : ℂ) ^ 2))‖ ≤ ‖a ν‖ := by
    have hev : ∀ᶠ ζ in comap im atTop, (0 : ℝ) ≤ ζ.im :=
      tendsto_comap.eventually (eventually_ge_atTop 0)
    filter_upwards [hev] with ζ hζ ν
    rw [term_norm]
    by_cases hν : a ν = 0
    · simp [hν]
    have hk : 0 ≤ 4 * π * (∑ τ, ν τ) / (n : ℝ) ^ 2 := by
      have := hS ν hν
      positivity
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg hk hζ
    linarith
  have hT := tendsto_tsum_of_dominated_convergence hsum hab hbound
  simp only [tsum_zero] at hT
  refine hT.congr' ?_
  have hev : ∀ᶠ ζ in comap im atTop, (0 : ℝ) < ζ.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [hev] with ζ hζ
  rw [hG ζ hζ]
  exact (hexp ζ hζ.le).tsum_eq
end ReciprocityTheory.ChartRestriction.G.FD.flowTermNormDecay
