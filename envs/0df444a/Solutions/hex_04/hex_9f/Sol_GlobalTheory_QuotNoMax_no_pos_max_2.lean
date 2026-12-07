-- Prove2me | solution 2 for GlobalTheory.QuotNoMax.no_pos_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:11.269525+00:00
-- url     : https://prove2.me/submissions/c3f5ee1c-9d98-4d5b-af5c-7e40b6b98c3f

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e2.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPf
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_0e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogSumSqFibreZeroAndNonposAtMaxStatement
import Definitions.hex_21.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_QuotientNoPositiveMaxOffCommonZeros
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_QuotNoMax_no_localMax
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_5d.hex_1f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_cpt_zero__5071344b4ecc
import Theorems.hex_6f.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigC_phla_nsmul
import Theorems.hex_e9.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigC_phla_sub
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_51.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_phla_add_nsmul
import Theorems.hex_28.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_eq
import Theorems.hex_10.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_sq
import Theorems.hex_c4.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_s_diffOn
import Theorems.hex_44.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sum_pnorm_sq
import Theorems.hex_fa.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sums_pos
import Theorems.hex_a2.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_cd_dmin
import Theorems.hex_b7.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_dmin_ne
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_0b.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_dmin_ne
import Theorems.hex_4a.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_phla_nsmul
import Theorems.hex_55.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_pnorm_sq
import Theorems.hex_48.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_dmin_ne
import Theorems.hex_88.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_eq
import Theorems.hex_9a.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_dmin_ne
import Theorems.hex_a8.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientMatrices_pnorm_eq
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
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
private theorem logq_lemma_4 {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (hf : f x ≠ 0) (h2 : Xa.th2 x ≠ 0) (h1 : Xa.th1 x ≠ 0) (he : Xa.et x ≠ 0)
    (hs : 0 < ∑ k, Complex.normSq (Fl.s k x)) :
    0 < X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2) ∧
    Real.log (X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2)) =
      Real.log (Complex.normSq (f x)) + Real.log (Complex.normSq (Xa.th2 x)) +
      Real.log (Complex.normSq (Xa.th1 x)) +
      ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) * Real.log (Complex.normSq (Xa.et x)) +
      (-((Xa.T : ℝ) + nd X + 6 + 1 / 2)) * Real.log (∑ k, Complex.normSq (Fl.s k x)) +
      (1 / 2) * phla X Xa.L x := by
  have hm : 0 < Xa.i * (Xa.g0 / 2) := by
    obtain ⟨k, hk⟩ := Xa.genus_even
    have := Xa.genus_pos
    have := Xa.i_pos
    exact Nat.mul_pos (by omega) (by omega)
  have hmR : ((Xa.i * (Xa.g0 / 2) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [OW.pnorm_sq X _ f hx, OW.pnorm_sq X _ Xa.th2 hx, OW.pnorm_sq X _ Xa.th1 hx,
    OW.pnorm_sq X _ Xa.et hx, OW.sum_pnorm_sq X _ Fl.s hx]
  have pf := Complex.normSq_pos.mpr hf
  have p2 := Complex.normSq_pos.mpr h2
  have p1 := Complex.normSq_pos.mpr h1
  have pe := Complex.normSq_pos.mpr he
  refine ⟨by positivity, ?_⟩
  rw [Real.log_div, Real.log_rpow, Real.log_mul, Real.log_rpow, Real.log_mul, Real.log_mul,
    Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul]
  · simp only [Real.log_exp]
    rw [OW.phla_add_nsmul X hx, BigC.phla_sub X hx, BigC.phla_sub X hx, BigC.phla_nsmul X hx,
      BigC.phla_nsmul X hx, BigC.phla_nsmul X hx]
    field_simp
    push_cast
    ring
  all_goals positivity
private theorem contDiffAt_two_phla_cpt {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (la : Wt X.Ψ r) (x0 : Frame X.Ψ r) {z : V (nd X)} (hz : z ∈ OmF X x0) :
    ContDiffAt ℝ 2 (fun w => phla X la (cpt X x0 w)) z := by
  have hO := (OntoB.isOpen_OmF X x0).mem_nhds hz
  have hlog : ∀ τ (i : Fin (r + 1)), ContDiffAt ℝ 2
      (fun w => Real.log ‖dmin X.Gm (cpt X x0 w) τ i‖) z := by
    intro τ i
    have hd : ContDiffAt ℝ 2 (fun w => dmin X.Gm (cpt X x0 w) τ i) z := by
      exact_mod_cast contDiffAt_infty.mp ((OntoB.cd_dmin X x0 τ i).contDiffAt) 2
    exact (hd.norm ℝ (OntoB.dmin_ne hz τ i)).log (norm_ne_zero_iff.mpr (OntoB.dmin_ne hz τ i))
  have hsum : ContDiffAt ℝ 2 (fun w => ∑ τ, ∑ i : Fin r, (la τ i : ℝ) *
      (Real.log ‖dmin X.Gm (cpt X x0 w) τ i.succ‖ -
        Real.log ‖dmin X.Gm (cpt X x0 w) τ i.castSucc‖)) z := by
    refine ContDiffAt.sum fun τ _ => ContDiffAt.sum fun i _ => ?_
    exact contDiffAt_const.mul ((hlog τ i.succ).sub (hlog τ i.castSucc))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hO] with w hw
  have hne : ∀ τ (i : Fin (r + 1)), dmin X.Gm (cpt X x0 w) τ i ≠ 0 :=
    fun τ i => OntoB.dmin_ne hw τ i
  have hq : ∀ τ (i : Fin r), 0 < ‖dmin X.Gm (cpt X x0 w) τ i.succ / dmin X.Gm (cpt X x0 w) τ i.castSucc‖ :=
    fun τ i => norm_pos_iff.mpr (div_ne_zero (hne _ _) (hne _ _))
  simp only [phla, Data.nfac]
  rw [Real.log_prod (fun τ _ => (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hq τ i) _).ne'),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hq τ i) _).ne'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_rpow (hq τ i), norm_div,
    Real.log_div (norm_ne_zero_iff.mpr (hne _ _)) (norm_ne_zero_iff.mpr (hne _ _))]
  ring
end GlobalTheory.QuotNoMax
end

set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.QuotNoMax
namespace GlobalTheory.QuotNoMax
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ), X.IsSec (Xa.Fp + Xa.T • Xa.L) f → let Φ : Frame X.Ψ r → ℝ := fun x => X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 * X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 * (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) / (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2); ∀ x0 ∈ X.dom, (∃ k, Fl.s k x0 ≠ 0) → 0 < Φ x0 → ¬ ∀ x ∈ X.dom, Φ x ≤ Φ x0 := by
  intro E _ _ _ r X Xa Fl f hf Φ x0 hx0 hk hΦ hmax
  obtain ⟨k0, hk0⟩ := hk
  have hU := OntoB.isOpen_OmF X x0
  have h0U : (0 : V (nd X)) ∈ OmF X x0 := by
    show cpt X x0 0 ∈ X.dom
    rw [DivLC.cpt_zero']
    exact hx0
  have d2 : DifferentiableOn ℂ Xa.th2 X.dom := Xa.secondTheta_vanishes.1.1.1.1
  have d1 : DifferentiableOn ℂ Xa.th1 X.dom := Xa.firstTheta_vanishes.1.1.1.1
  have de : DifferentiableOn ℂ Xa.et X.dom := Xa.et_sec.1
  have ha := OntoB.hol_comp X x0 hf.1
  have hb := OntoB.hol_comp X x0 d2
  have hc := OntoB.hol_comp X x0 d1
  have hd := OntoB.hol_comp X x0 de
  have hs : ∀ k, DifferentiableOn ℂ (fun z => Fl.s k (cpt X x0 z)) (OmF X x0) :=
    fun k => OntoB.hol_comp X x0 (OW.s_diffOn Fl k)

  have hi : Xa.i ≠ 0 := by have := Xa.i_pos; omega
  have hg : Xa.g0 / 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := Xa.genus_even
    have := Xa.genus_pos
    omega
  have hΦ' : 0 < X.pnorm (Xa.Fp + Xa.T • Xa.L) f x0 ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x0 ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x0 ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x0 ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x0 ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2) := hΦ
  have hf0 : f x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm (Xa.Fp + Xa.T • Xa.L) f x0 = 0 := by rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp at hΦ'
  have h20 : Xa.th2 x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x0 = 0 := by
      rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp at hΦ'
  have h10 : Xa.th1 x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x0 = 0 := by rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp at hΦ'
  have he0 : Xa.et x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x0 = 0 := by
      rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp [hi, hg] at hΦ'

  have cont : ∀ {g : Frame X.Ψ r → ℂ}, DifferentiableOn ℂ (fun z => g (cpt X x0 z)) (OmF X x0) →
      g x0 ≠ 0 → ∀ᶠ z in 𝓝 (0 : V (nd X)), g (cpt X x0 z) ≠ 0 := by
    intro g hg' hg0
    exact (hg'.continuousOn.continuousAt (hU.mem_nhds h0U)).eventually_ne
      (by simpa only [DivLC.cpt_zero'] using hg0)
  have hev : ∀ᶠ z in 𝓝 (0 : V (nd X)), cpt X x0 z ∈ X.dom ∧ f (cpt X x0 z) ≠ 0 ∧
      Xa.th2 (cpt X x0 z) ≠ 0 ∧ Xa.th1 (cpt X x0 z) ≠ 0 ∧ Xa.et (cpt X x0 z) ≠ 0 ∧
      Fl.s k0 (cpt X x0 z) ≠ 0 := by
    filter_upwards [hU.mem_nhds h0U, cont ha hf0, cont hb h20, cont hc h10, cont hd he0,
      cont (hs k0) hk0] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hl0 := (logq_lemma_4 X Xa Fl f hx0 hf0 h20 h10 he0 (OW.sums_pos Fl hk0)).2

  have hLM : IsLocalMax (fun z => Real.log (Complex.normSq (f (cpt X x0 z))) +
      Real.log (Complex.normSq (Xa.th2 (cpt X x0 z))) + Real.log (Complex.normSq (Xa.th1 (cpt X x0 z))) +
      ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) * Real.log (Complex.normSq (Xa.et (cpt X x0 z))) +
      (-((Xa.T : ℝ) + nd X + 6 + 1 / 2)) * Real.log (∑ k, Complex.normSq (Fl.s k (cpt X x0 z))) +
      (1 / 2) * phla X Xa.L (cpt X x0 z)) 0 := by
    refine Filter.Eventually.mono hev ?_
    rintro z ⟨hzd, h2, h3, h4, h5, h6⟩
    obtain ⟨hpz, hlz⟩ := logq_lemma_4 X Xa Fl f hzd h2 h3 h4 h5 (OW.sums_pos Fl h6)
    have hle : Real.log (X.pnorm (Xa.Fp + Xa.T • Xa.L) f (cpt X x0 z) ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 (cpt X x0 z) ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 (cpt X x0 z) ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et (cpt X x0 z) ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) (cpt X x0 z) ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2)) ≤ Real.log (X.pnorm (Xa.Fp + Xa.T • Xa.L) f x0 ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x0 ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x0 ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x0 ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x0 ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2)) :=
      Real.log_le_log hpz (hmax _ hzd)
    simp only [DivLC.cpt_zero']
    linarith
  exact no_localMax hU h0U ha hb hc hd (by simpa only [DivLC.cpt_zero'] using hf0)
    (by simpa only [DivLC.cpt_zero'] using h20) (by simpa only [DivLC.cpt_zero'] using h10)
    (by simpa only [DivLC.cpt_zero'] using he0) hs (k0 := k0)
    (by simpa only [DivLC.cpt_zero'] using hk0) (contDiffAt_two_phla_cpt X Xa.L x0 h0U)
    (fun ξ hξ => Xa.posL x0 hx0 0 h0U ξ hξ) _ _ hLM
end GlobalTheory.QuotNoMax
