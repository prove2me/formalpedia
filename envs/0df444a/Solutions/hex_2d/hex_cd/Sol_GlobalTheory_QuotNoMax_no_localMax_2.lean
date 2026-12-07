-- Prove2me | solution 2 for GlobalTheory.QuotNoMax.no_localMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:51.821779+00:00
-- url     : https://prove2.me/submissions/64cef277-81bb-403c-826c-fd52a38c94df

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e2.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPf
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_0e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogSumSqFibreZeroAndNonposAtMaxStatement
import Definitions.hex_21.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_QuotientNoPositiveMaxOffCommonZeros
import Theorems.hex_a7.hex_da.Thm_GlobalTheory_QuotNoMax_exists_dir
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_61.Thm_GlobalTheory_T_levi_log_sum_sq_fibre_zero_and_nonpos_at_max
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_35.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sumSq_cdAt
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
import Theorems.hex_cb.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_const_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
private theorem contDiffAt_two_log_sum_normSq {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {z0 : V n} (hz : z0 ∈ U) {M : ℕ}
    {w : Fin M → V n → ℂ} (hw : ∀ k, DifferentiableOn ℂ (w k) U)
    (hp : 0 < ∑ k, Complex.normSq (w k z0)) :
    ContDiffAt ℝ 2 (fun z => Real.log (∑ k, Complex.normSq (w k z))) z0 := by
  have h := (OW.sumSq_cdAt hU hw hz).log hp.ne'
  exact_mod_cast contDiffAt_infty.mp h 2
private theorem re_leviV_add {n : ℕ} {f g : V n → ℝ} {x : V n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) {ξ : Fin n → ℂ} :
    (leviV n (fun y => ((f y + g y : ℝ) : ℂ)) x ξ).re =
      (leviV n (fun y => (f y : ℂ)) x ξ).re + (leviV n (fun y => (g y : ℂ)) x ξ).re := by
  rw [ReciprocityTheory.L2DbarEstimates.Y.LocalMaximumSecondDerivative.leviV_ofReal_add hf hg, Complex.add_re]
private theorem exists_pow_mul_mul_mem_subring {n : ℕ} {f : V n → ℝ} {x : V n} (c : ℝ) (hf : ContDiffAt ℝ 2 f x)
    {ξ : Fin n → ℂ} :
    (leviV n (fun y => ((c * f y : ℝ) : ℂ)) x ξ).re = c * (leviV n (fun y => (f y : ℂ)) x ξ).re := by
  rw [ReciprocityTheory.L2DbarEstimates.Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul c hf, Complex.re_ofReal_mul]
end GlobalTheory.QuotNoMax
end

set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.QuotNoMax
namespace GlobalTheory.QuotNoMax
theorem _root_.solution {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {z0 : V n} (hz : z0 ∈ U) {a b c d : V n → ℂ}
    (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U) (hc : DifferentiableOn ℂ c U)
    (hd : DifferentiableOn ℂ d U) (ha0 : a z0 ≠ 0) (hb0 : b z0 ≠ 0) (hc0 : c z0 ≠ 0) (hd0 : d z0 ≠ 0)
    {s : Fin n → V n → ℂ} (hs : ∀ k, DifferentiableOn ℂ (s k) U) {k0 : Fin n} (hs0 : s k0 z0 ≠ 0)
    {φ : V n → ℝ} (hφ : ContDiffAt ℝ 2 φ z0)
    (hpos : ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < (leviV n (fun w => ((φ w : ℝ) : ℂ)) z0 ξ).re) (t e : ℝ) :
    ¬ IsLocalMax (fun z => Real.log (Complex.normSq (a z)) + Real.log (Complex.normSq (b z)) +
      Real.log (Complex.normSq (c z)) + t * Real.log (Complex.normSq (d z)) +
      e * Real.log (∑ k, Complex.normSq (s k z)) + (1 / 2) * φ z) z0 := by
  intro hmax
  have hUz : U ∈ 𝓝 z0 := hU.mem_nhds hz
  have hev : ∀ {f : V n → ℂ}, DifferentiableOn ℂ f U → ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ f z := by
    intro f hf
    filter_upwards [hUz] with z hzU using hf.differentiableAt (hU.mem_nhds hzU)
  obtain ⟨ξ, hξ0, hξ⟩ := exists_dir s k0 z0 ((hs k0).differentiableAt hUz).continuousAt hs0
  have hT := GlobalTheory.T.levi_log_sum_sq_fibre_zero_and_nonpos_at_max n z0 ξ

  have hone : ∀ {f : V n → ℂ}, DifferentiableOn ℂ f U → f z0 ≠ 0 →
      (leviV n (fun z => ((Real.log (Complex.normSq (f z)) : ℝ) : ℂ)) z0 ξ).re = 0 := by
    intro f hf hf0
    have hq : ∀ _k : Fin 1, fderiv ℂ (fun z => f z / f z) z0 (WithLp.toLp 2 ξ) = 0 := by
      intro _
      have hc1 : (fun z => f z / f z) =ᶠ[𝓝 z0] fun _ => (1 : ℂ) := by
        filter_upwards [((hf.differentiableAt hUz).continuousAt).eventually_ne hf0] with z hz
          using div_self hz
      rw [hc1.fderiv_eq]
      simp
    have h1 := hT.1 1 (fun _ => f) 0 (fun _ => hev hf) hf0 hq
    have heq : (fun z => ((Real.log (Complex.normSq (f z)) : ℝ) : ℂ)) =
        fun z => ((Real.log (∑ k : Fin 1, ‖(fun _ => f) k z‖ ^ 2) : ℝ) : ℂ) := by
      funext z
      rw [Fin.sum_univ_one, Complex.normSq_eq_norm_sq]
    rw [heq]
    exact h1

  have hS : (leviV n (fun z => ((Real.log (∑ k, Complex.normSq (s k z)) : ℝ) : ℂ)) z0 ξ).re = 0 := by
    have h1 := hT.1 n s k0 (fun k => hev (hs k)) hs0 hξ
    have heq : (fun z => ((Real.log (∑ k, Complex.normSq (s k z)) : ℝ) : ℂ)) =
        fun z => ((Real.log (∑ k, ‖s k z‖ ^ 2) : ℝ) : ℂ) := by
      funext z
      simp only [Complex.normSq_eq_norm_sq]
    rw [heq]
    exact h1

  have cone : ∀ {f : V n → ℂ}, DifferentiableOn ℂ f U → f z0 ≠ 0 →
      ContDiffAt ℝ 2 (fun z => Real.log (Complex.normSq (f z))) z0 := by
    intro f hf hf0
    have h := contDiffAt_two_log_sum_normSq hU hz (w := fun _ : Fin 1 => f) (fun _ => hf)
      (by simpa using Complex.normSq_pos.mpr hf0)
    simpa using h
  have hsp : 0 < ∑ k, Complex.normSq (s k z0) :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr hs0)
      (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (s k z0)) (Finset.mem_univ k0))
  have cA := cone ha ha0
  have cB := cone hb hb0
  have cC := cone hc hc0
  have cD := cone hd hd0
  have cS := contDiffAt_two_log_sum_normSq hU hz hs hsp
  have cDt : ContDiffAt ℝ 2 (fun z => t * Real.log (Complex.normSq (d z))) z0 :=
    contDiffAt_const.mul cD
  have cSe : ContDiffAt ℝ 2 (fun z => e * Real.log (∑ k, Complex.normSq (s k z))) z0 :=
    contDiffAt_const.mul cS
  have cH : ContDiffAt ℝ 2 (fun z => (1 / 2 : ℝ) * φ z) z0 := contDiffAt_const.mul hφ
  have cF := ((((cA.add cB).add cC).add cDt).add cSe).add cH
  have hle := hT.2 _ cF hmax
  rw [re_leviV_add ((((cA.add cB).add cC).add cDt).add cSe) cH,
    re_leviV_add (((cA.add cB).add cC).add cDt) cSe,
    re_leviV_add ((cA.add cB).add cC) cDt,
    re_leviV_add (cA.add cB) cC, re_leviV_add cA cB,
    exists_pow_mul_mul_mem_subring t cD, exists_pow_mul_mul_mem_subring e cS, exists_pow_mul_mul_mem_subring (1 / 2) hφ,
    hone ha ha0, hone hb hb0, hone hc hc0, hone hd hd0, hS] at hle
  have hp := hpos ξ hξ0
  linarith
end GlobalTheory.QuotNoMax
