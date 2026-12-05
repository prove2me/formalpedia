-- Prove2me | solution 1 for GlobalTheory.InterpolationClosed.kronHolPsi_interp_interpC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:01:40.485933+00:00
-- url     : https://prove2.me/submissions/c7fc2782-df3a-49bd-b04c-48d34de7875b

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_6b.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfB
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_ac.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_UnfoldPoincareOnto
import Definitions.hex_59.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetFderivNeZeroOrbit
import Definitions.hex_5f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KronHolPsiOf
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnOfCharts
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableIndicatorOfContOn
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralLtTopOfCutoff
import Definitions.hex_2c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_WeightContDiffOn
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_VanishOfSimpleZero
import Definitions.hex_c3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_StrictMargin
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KronHolPsiInterpInterpC
import Theorems.hex_e8.hex_57.Thm_GlobalTheory_FrameMeasureClosed_frameMeas_holds
import Theorems.hex_2d.hex_de.Thm_GlobalTheory_FrameMeasureClosed_kapGG_holds
import Theorems.hex_bb.hex_45.Thm_GlobalTheory_FrameMeasureClosed_measInv_holds
import Theorems.hex_b5.hex_8e.Thm_GlobalTheory_FramePotential_frame_potential_basic
import Theorems.hex_29.hex_db.Thm_GlobalTheory_FrameSumBound_frame_sum_bound
import Theorems.hex_be.hex_20.Thm_GlobalTheory_InterpC_main
import Theorems.hex_fe.hex_d4.Thm_GlobalTheory_KronAssembly_kronHolPsi_of
import Theorems.hex_28.hex_36.Thm_GlobalTheory_KronMetric_continuousOn_of_charts
import Theorems.hex_3b.hex_85.Thm_GlobalTheory_KronMetric_exp_neg_add
import Theorems.hex_02.hex_f0.Thm_GlobalTheory_KronMetric_inv_lact
import Theorems.hex_ab.hex_3e.Thm_GlobalTheory_KronMetric_inv_rmul
import Theorems.hex_63.hex_62.Thm_GlobalTheory_KronOff_vanish_off
import Theorems.hex_1b.hex_f2.Thm_GlobalTheory_KronSolve_integrand_eq
import Theorems.hex_99.hex_38.Thm_GlobalTheory_KronSolve_levi_weight
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_KronSolve_weight_contDiffOn
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_KronValue_lintegral_ball_lt_top
import Theorems.hex_ce.hex_fe.Thm_GlobalTheory_KronValue_lintegral_lt_top_of_cutoff
import Theorems.hex_f5.hex_30.Thm_GlobalTheory_KronValue_pnorm_eq
import Theorems.hex_2b.hex_77.Thm_GlobalTheory_MinorRatioNear_minorRatio_near
import Theorems.hex_c4.hex_53.Thm_GlobalTheory_NormFactor_nfac_transform
import Theorems.hex_0e.hex_10.Thm_GlobalTheory_OrbitCoord_exists_swap
import Theorems.hex_50.hex_a1.Thm_GlobalTheory_OrthNear_orthNear
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_PairUnfold_pairUnfold_of_unfold
import Theorems.hex_10.hex_24.Thm_GlobalTheory_PoincareAssembly_poinStatement_of
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_PointSup_pointSup
import Theorems.hex_1a.hex_c8.Thm_GlobalTheory_Unfold_lintegral_unfold
import Theorems.hex_23.hex_b3.Thm_GlobalTheory_UnfoldComplex_unfold_integral
import Theorems.hex_03.hex_e6.Thm_GlobalTheory_differentiableOn_tsum_of_norm_le
import Theorems.hex_fd.hex_84.Thm_GlobalTheory_grpSep
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_kaFrame
import Theorems.hex_14.hex_3c.Thm_GlobalTheory_kaUnfold_of_unfold_of_kappa
import Theorems.hex_3c.hex_e4.Thm_GlobalTheory_norm_le_sqrt_weight_near_orthonormal
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_poincare_sqIntegrable_fundSet
import Theorems.hex_8e.hex_58.Thm_GlobalTheory_vanishAtS_holds
import Theorems.hex_d0.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_T_cd
import Theorems.hex_86.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_eF_contDiffAt
import Theorems.hex_7c.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isCompact_subF
import Theorems.hex_0f.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_leviT_nonneg
import Theorems.hex_49.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_levi_rhF_nonneg
import Theorems.hex_0d.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_contDiffAt
import Theorems.hex_fc.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_nonneg
import Theorems.hex_00.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_bchar_mul
import Theorems.hex_ba.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_bchar_oneF
import Theorems.hex_4a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_invF_mem
import Theorems.hex_51.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_isOpen_cell
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_a6.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_nfac_contOn
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_54.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_invF
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_closed
import Theorems.hex_b2.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_compact
import Theorems.hex_21.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_coord_ne_of_det
import Theorems.hex_64.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_contDiff
import Theorems.hex_f6.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_norm_le
import Theorems.hex_0c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_one
import Theorems.hex_71.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_zero
import Theorems.hex_5b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_compact
import Theorems.hex_e4.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_levi
import Theorems.hex_4a.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_epunct_smooth
import Theorems.hex_9b.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ext_glue
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_cd.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hormander_open
import Theorems.hex_d6.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_isOpen_punct
import Theorems.hex_bb.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_iso_zero
import Theorems.hex_da.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_levi_unif
import Theorems.hex_75.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_norm_pair_sq_le
import Theorems.hex_80.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_continuousOn
import Theorems.hex_7c.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_nonneg
import Theorems.hex_94.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_pos
import Theorems.hex_f4.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_sq_le_two
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_38.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_bdd
import Theorems.hex_f1.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_cut_zero
import Theorems.hex_c3.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_levi
import Theorems.hex_c6.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_smooth
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_a0.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_chi_ne_zero
import Theorems.hex_fa.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_pnorm_orth
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_45.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OmFConnStatement_holds
import Theorems.hex_be.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_cd_cpt
import Theorems.hex_4f.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_continuousOn
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_52.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_ka_contDiffAt
import Theorems.hex_d0.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_measurable_densF
import Theorems.hex_5c.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoD_null_zero
import Theorems.hex_9c.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_bchar_ne
import Theorems.hex_84.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_chi_norm
import Theorems.hex_8b.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_expPhla_cont
import Theorems.hex_5f.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_nfac_cont
import Theorems.hex_ea.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_nfac_pos
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_48.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_gram_lact
import Theorems.hex_80.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RhGradFStatement_holds
import Theorems.hex_67.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_bigCellStatement_holds
import Theorems.hex_a7.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_exhaustG_holds
import Theorems.hex_ec.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_extF_of
import Theorems.hex_da.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_interp_of
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_d1.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_onto_of
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.FrameMeasureClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem extF_holds : ExtFStatement (E := E) :=
  extF_of lu_holds frameMeas_holds
end GlobalTheory.FrameMeasureClosed
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.FrameMeasureClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem measure_statements :
    (KapGGStatement (E := E)) ∧ (MeasInvStatement (E := E)) ∧ (FrameMeasStatement (E := E)) ∧
      (ExtFStatement (E := E)) :=
  ⟨kapGG_holds, measInv_holds, frameMeas_holds, extF_holds⟩
end GlobalTheory.FrameMeasureClosed
end
section
namespace GlobalTheory.KronMetric
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem kronMetric :
    (NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E)) → (∀ (r : ℕ) (X : Data E r) (la : Wt X.Ψ r), ∀ ψ : Frame X.Ψ r → ℝ, IsInvFn X ψ → (∀ x0, IsOrth X x0 → ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0)) → (∃ C : ℝ, ∀ x ∈ X.dom, ψ x ≤ C) → ContinuousOn ψ X.dom ∧ IsMetricW X la (X.dom.indicator fun x => ENNReal.ofReal (Real.exp (-(phla X la x + ψ x)))) ∧ WLower X la (X.dom.indicator fun x => ENNReal.ofReal (Real.exp (-(phla X la x + ψ x))))) := by
  rintro ⟨hR, hL, -⟩ r X la ψ hinv hs ⟨C, hC⟩
  classical
  have hψc : ContinuousOn ψ X.dom := continuousOn_of_charts hinv fun x0 h => (hs x0 h).continuousOn
  refine ⟨hψc, ⟨?_, ?_, ?_⟩, Real.exp (-C), Real.exp_pos _, ?_⟩
  · have hc : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-(phla X la x + ψ x)))) X.dom := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine (((ExtFPf.nfac_contOn X la).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hψc.neg)).congr fun x hx => ?_
      exact exp_neg_add X la ψ hx
    rw [← Set.piecewise_eq_indicator]
    exact hc.measurable_piecewise continuousOn_const (FourierCoefficientDomain.isOpen_dom X).measurableSet
  · intro x hx b hb
    have hxb := OntoS.dom_rmul X hx hb
    have hpos : 0 < ‖bchar la b‖ := norm_pos_iff.2 (OntoE.bchar_ne X la hb)
    rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hx, exp_neg_add X la ψ hxb,
      exp_neg_add X la ψ hx, hR r X la x hx b hb, inv_rmul hinv hx hb,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  · intro γ hγ x hx
    have hγx := OntoS.dom_lact X hγ hx
    rw [Set.indicator_of_mem hγx, Set.indicator_of_mem hx, exp_neg_add X la ψ hγx,
      exp_neg_add X la ψ hx, hL r X la γ hγ x hx, inv_lact hinv hγ hx]
  · intro x hx
    rw [Set.indicator_of_mem hx, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith [hC x hx]
end GlobalTheory.KronMetric
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.KronValue
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem value_and_integrability : (VanishAtSStatement (E := E)) → (∀ (r : ℕ) (X : Data E r) (la L : Wt X.Ψ r) (w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r) (bb ε δ : ℝ) (χ F : V (nd X) → ℂ), 0 < nd X → IsOrth X x0 → X.IsBddSec L w0 → (∀ k, X.IsBddSec L (s k)) → ContinuousOn ψ X.dom → (∃ C : ℝ, ∀ x ∈ X.dom, ψ x ≤ C) → 0 ≤ bb → 0 < ε → Metric.closedBall (0 : V (nd X)) δ ⊆ OmF X x0 → Continuous χ → (∀ z, ‖z‖ ≤ ε → χ z = 1) → (∀ z, δ ≤ ‖z‖ → χ z = 0) → DifferentiableOn ℂ F (OmF X x0) → ∫⁻ z, ENNReal.ofReal (‖χ z - F z‖ ^ 2 * Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z * (∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2) ^ (-(nd X : ℝ))) ∂muF X x0 < ⊤ → w0 x0 ≠ 0 → (∀ k, s k x0 = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => s k (cpt X (x0) z) / w0 (cpt X (x0) z) : V (nd X))) 0).det ≠ 0 → F 0 = 1 ∧ InAt X x0 (X.dom.indicator fun x => ENNReal.ofReal (Real.exp (-(phla X la x + ψ x)))) bb F ∧ ∀ C : Set (Frame X.Ψ r), IsCompact C → C ⊆ X.dom → ∫⁻ z in sat X x0 C, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-phla X la (cpt X x0 z))) ∂muF X x0 < ⊤) := by
  intro hV r X la L w0 s ψ x0 bb ε δ χ F hn ho hw0 hs hψ hψC hbb hε hB hχ hχ1 hχ0 hF hfin hw0x hsx hdet
  have hΩ := OntoB.isOpen_OmF X x0
  have h0 : (0 : V (nd X)) ∈ OmF X x0 := IW.zero_mem_OmF X x0 ho
  have hcpt : Continuous (cpt X x0) := (OntoB.cd_cpt X x0).continuous
  set w : V (nd X) → ℝ := fun z =>
    Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z with hwdef
  have hka : ∀ z, 0 < kaF X x0 bb z := fun z => Real.exp_pos _
  have hwpos : ∀ z ∈ OmF X x0, 0 < w z := fun z _ => div_pos (Real.exp_pos _) (hka z)
  have hw : ContinuousOn w (OmF X x0) := by
    have h1 := OntoE.expPhla_cont X x0 la
    have h2 : ContinuousOn (fun z => Real.exp (-ψ (cpt X x0 z))) (OmF X x0) :=
      Real.continuous_exp.comp_continuousOn (hψ.comp hcpt.continuousOn fun _ hz => hz).neg
    have h3 : ContinuousOn (kaF X x0 bb) (OmF X x0) := fun z hz =>
      (OntoB.ka_contDiffAt bb hz).continuousAt.continuousWithinAt
    refine ((h1.mul h2).div h3 fun z _ => (hka z).ne').congr fun z _ => ?_
    simp only [hwdef, Pi.div_apply, Pi.mul_apply]
    rw [← Real.exp_add, neg_add]
  have hfin' : ∫⁻ z, ENNReal.ofReal (‖χ z - F z‖ ^ 2 * w z *
      (∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2) ^ (-(nd X : ℝ))) ∂muF X x0 < ⊤ := by
    simpa only [hwdef, mul_div_assoc] using hfin
  have hS : ∀ z, ∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2 =
      (∑ k, ‖s k (cpt X x0 z)‖ ^ 2) * X.nfac L (cpt X x0 z) ^ 2 := fun z => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [pnorm_eq, mul_pow]
  have hsd : ∀ k, DifferentiableOn ℂ (fun z => s k (cpt X x0 z)) (OmF X x0) := fun k =>
    OntoB.hol_comp X x0 (hs k).1.1
  have hmain : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * w z) ∂muF X x0 < ⊤ := by
    choose C hC using fun k => (hs k).2
    refine lintegral_lt_top_of_cutoff hΩ OntoB.densF_continuousOn hw hwpos hB hχ hχ0
      (M := ∑ k, C k ^ 2) (fun z hz => Finset.sum_le_sum fun k _ => ?_) ?_ (Nat.cast_nonneg _) hfin'
    · have hp : 0 ≤ X.pnorm L (s k) (cpt X x0 z) := by
        rw [pnorm_eq]; exact mul_nonneg (norm_nonneg _) (OntoE.nfac_pos X x0 hz).le
      exact pow_le_pow_left₀ hp (hC k _ hz) 2
    · obtain ⟨k, hk⟩ := HE.coord_ne_of_det hn hdet
      have hne : ∃ z ∈ OmF X x0, s k (cpt X x0 z) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hk
        filter_upwards [hΩ.mem_nhds h0] with z hz
        simp [hall z hz]
      have hnull := OntoD.null_zero hΩ (OmFConnStatement_holds r X x0 ho) (hsd k) hne
      rw [ae_restrict_iff' hΩ.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz hzΩ
      have hsk : s k (cpt X x0 z) ≠ 0 := fun h => hz ⟨hzΩ, h⟩
      rw [hS]
      refine mul_pos ?_ (pow_pos (OntoE.nfac_pos X x0 hzΩ) 2)
      exact Finset.sum_pos' (fun _ _ => by positivity)
        ⟨k, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hsk) 2⟩
  have haeΩ : ∀ᵐ z ∂muF X x0, z ∈ OmF X x0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.measurableSet)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Δ, zOf, bOf, -, -, -, -, -, hLU⟩ := lu_holds r X x0 ho
    have hz : ∀ z ∈ OmF X x0, zOf (cpt X x0 z) = z := fun z hz => by
      have := (hLU z hz _ (ExtFPf.oneF_mem X)).2.1
      rwa [ExtFPf.rmul_oneF] at this
    obtain ⟨ρ0, hρ0, hρB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds h0)
    set ρ := min ρ0 ε
    have hρ : 0 < ρ := lt_min hρ0 hε
    have hcB : Metric.closedBall (0 : V (nd X)) ρ ⊆ OmF X x0 :=
      (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hρB
    have hbB : Metric.ball (0 : V (nd X)) ρ ⊆ OmF X x0 := Metric.ball_subset_closedBall.trans hcB
    have key := hV r X x0 hn ho (IW.orth_mem_dom X x0 ho) (fun y => 1 - F (zOf y)) w0 s ρ hρ
      (((differentiableOn_const (1 : ℂ)).sub (hF.mono hbB)).congr fun z hz' => by
        simp [hz z (hbB hz')])
      (fun k => (hsd k).mono hbB) ((OntoB.hol_comp X x0 hw0.1.1).mono hbB) hw0x hsx hdet ?_
    · have h00 : zOf x0 = 0 := by simpa [IW.cpt_zero] using hz 0 h0
      simp only [h00] at key
      exact (sub_eq_zero.1 key).symm
    · refine lintegral_ball_lt_top hΩ OntoB.densF_continuousOn (fun z => OntoB.densF_pos)
        (w := fun z => w z * (X.nfac L (cpt X x0 z) ^ 2) ^ (-(nd X : ℝ))) ?_ ?_ hρ hcB ?_ ?_ hfin'
      · exact hw.mul (((OntoE.nfac_cont X x0 L).pow 2).rpow_const fun z hz' =>
          Or.inl (pow_pos (OntoE.nfac_pos X x0 hz') 2).ne')
      · exact fun z hz' => mul_pos (hwpos z hz')
          (Real.rpow_pos_of_pos (pow_pos (OntoE.nfac_pos X x0 hz') 2) _)
      · intro z; positivity
      · intro z hz'
        have : ‖z‖ ≤ ε := (mem_ball_zero_iff.1 hz').le.trans (min_le_right _ _)
        rw [hS, Real.mul_rpow (by positivity) (by positivity), hχ1 z this, hz z (hbB hz')]
        ring
  · unfold InAt
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hmain
    filter_upwards [haeΩ] with z hz
    have hz' : cpt X x0 z ∈ X.dom := hz
    rw [Set.indicator_of_mem hz', ← ENNReal.ofReal_mul (div_nonneg (by positivity) (hka z).le)]
    congr 1
    simp only [hwdef]; ring
  · intro C _ _
    obtain ⟨A, hA⟩ := hψC
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun z => ENNReal.ofReal (Real.exp A) *
      ENNReal.ofReal (‖F z‖ ^ 2 * w z)) ?_) ?_
    · filter_upwards [haeΩ] with z hz
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [hwdef, kaF]
      rw [← Real.exp_sub, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [hA _ hz, mul_nonneg hbb (ExF.rhF_nonneg X x0 ho hz)]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmain
end GlobalTheory.KronValue
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.OrbitCoord
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem det_fderiv_ne_zero_orbit : (KapGGStatement (E := E)) → (∀ (r : ℕ) (X : Data E r) (L : Wt X.Ψ r) (w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ), X.IsSec L w0 → (∀ k, X.IsSec L (s k)) → ∀ x ∈ X.dom, w0 x ≠ 0 → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => s k (cpt X (x) z) / w0 (cpt X (x) z) : V (nd X))) 0).det ≠ 0 → ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => s k (cpt X (lact γ (rmul x b)) z) / w0 (cpt X (lact γ (rmul x b)) z) : V (nd X))) 0).det ≠ 0) := by
  intro hK r X L w0 s hw0 hs x hx hwx hdet γ hγ b hb
  obtain ⟨U, Φ, bf, hU, h0U, hΦ, hΦ0, hsw⟩ := exists_swap X hb
  set y := lact γ (rmul x b) with hy
  have hyd : y ∈ X.dom := OntoS.dom_lact X hγ (OntoS.dom_rmul X hx hb)
  have hcpt : ∀ z ∈ U, cpt X y z = lact γ (rmul (cpt X x (Φ z)) (bf z)) := by
    intro z hz
    unfold cpt
    rw [hy, ← FundSetPf.lact_rmul, ExtFPf.rmul_assoc, (hsw z hz).2, ExtFPf.rmul_assoc]
  have h0y : (0 : V (nd X)) ∈ OmF X y := by
    show cpt X y 0 ∈ X.dom
    rwa [IW.cpt_zero]
  have h0x : (0 : V (nd X)) ∈ OmF X x := by
    show cpt X x 0 ∈ X.dom
    rwa [IW.cpt_zero]
  have hJ : (fderiv ℂ Φ 0).det = bchar (kapW X) (bf 0) :=
    hK r X y x γ (U ∩ OmF X y) Φ bf (hU.inter (OntoB.isOpen_OmF X y)) (hΦ.mono Set.inter_subset_left)
      (fun z hz => ⟨hz.2, (hsw z hz.1).1, hcpt z hz.1⟩) 0 ⟨h0U, h0y⟩
  have hJ0 : (fderiv ℂ Φ 0).det ≠ 0 := hJ ▸ OntoE.bchar_ne X _ (hsw 0 h0U).1
  have hΦd : DifferentiableAt ℂ Φ 0 := hΦ.differentiableAt (hU.mem_nhds h0U)
  have hnx : OmF X x ∈ 𝓝 (0 : V (nd X)) := (OntoB.isOpen_OmF X x).mem_nhds h0x
  set F : V (nd X) → V (nd X) := fun z : V (nd X) =>
    (WithLp.toLp 2 fun k => s k (cpt X (x) z) / w0 (cpt X (x) z) : V (nd X)) with hF
  have hFd : DifferentiableAt ℂ F 0 := by
    have hw : DifferentiableAt ℂ (fun z => w0 (cpt X x z)) 0 :=
      (OntoB.hol_comp X x hw0.1).differentiableAt hnx
    have hsk : ∀ k, DifferentiableAt ℂ (fun z => s k (cpt X x z)) 0 := fun k =>
      (OntoB.hol_comp X x (hs k).1).differentiableAt hnx
    rw [hF]
    refine (differentiableAt_piLp 2).2 fun k => ?_
    have hne : w0 (cpt X x 0) ≠ 0 := by rwa [IW.cpt_zero]
    have := (hsk k).mul (hw.inv hne)
    simp only [div_eq_mul_inv]
    exact this
  have hev : (fun z : V (nd X) => (WithLp.toLp 2 fun k =>
      s k (cpt X y z) / w0 (cpt X y z) : V (nd X))) =ᶠ[𝓝 0] F ∘ Φ := by
    have h1 : ∀ᶠ z in 𝓝 (0 : V (nd X)), Φ z ∈ OmF X x :=
      hΦd.continuousAt.preimage_mem_nhds (by rwa [hΦ0])
    filter_upwards [hU.mem_nhds h0U, h1] with z hz hzx
    have hzx' : cpt X x (Φ z) ∈ X.dom := hzx
    have hbz := (hsw z hz).1
    have hd := OntoS.dom_rmul X hzx' hbz
    have hχ : X.χ L γ ≠ 0 := by
      intro h
      have := OntoE.chi_norm X L hγ
      rw [h, norm_zero] at this
      exact zero_ne_one this
    show _ = F (Φ z)
    rw [hF]
    show (WithLp.toLp 2 _ : V (nd X)) = WithLp.toLp 2 _
    congr 1
    funext k
    rw [hcpt z hz, (hs k).2.2 γ hγ _ hd, hw0.2.2 γ hγ _ hd, mul_div_mul_left _ _ hχ,
      (hs k).2.1 _ hzx' _ hbz, hw0.2.1 _ hzx' _ hbz, mul_div_mul_left _ _ (OntoE.bchar_ne X L hbz)]
  rw [hev.fderiv_eq, fderiv_comp 0 (by rwa [hΦ0]) hΦd, hΦ0]
  have : ((fderiv ℂ F 0).comp (fderiv ℂ Φ 0)).det = (fderiv ℂ F 0).det * (fderiv ℂ Φ 0).det := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_comp]
    rfl
  rw [this]
  exact mul_ne_zero hdet hJ0
end GlobalTheory.OrbitCoord
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
theorem interp_euclid (hU : IsOpen U) (e : V n → ℝ) (he : ContDiffOn ℝ ∞ e U)
    (hel : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (e w : ℂ)) y ξ).re)
    (hec : ∀ a, IsCompact {y | y ∈ U ∧ e y ≤ a}) (he0 : ∀ y ∈ U, 0 ≤ e y)
    (s : Fin n → V n → ℂ) (hs : ∀ k, DifferentiableOn ℂ (s k) U) (k0 : Fin n)
    (hgn : ∀ W : Set (V n), IsOpen W → W ⊆ U → W.Nonempty → ∃ y ∈ W, s k0 y ≠ 0)
    (ψ : V n → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hψl : ∀ y ∈ U, ∀ ξ : Fin n → ℂ, 0 ≤ (leviV n (fun w => (ψ w : ℂ)) y ξ).re)
    (ε : ℝ) (hε : 0 < ε) (hball : closedBall (0 : V n) (2 * ε) ⊆ U)
    (hiso : ∀ y ∈ closedBall (0 : V n) (2 * ε), (∀ k, s k y = 0) → y = 0)
    (c : ℝ) (hc : 0 < c)
    (hpos : ∀ y ∈ closedBall (0 : V n) (2 * ε), ∀ ξ : Fin n → ℂ,
      c * ∑ j, ‖ξ j‖ ^ 2 ≤ (leviV n (fun w => (ψ w : ℂ)) y ξ).re) :
    ∃ F : V n → ℂ, DifferentiableOn ℂ F U ∧
      ∫⁻ y in U, ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) *
        nsq s y ^ (-(n : ℝ))) < ⊤ := by
  set U' := {y | y ∈ U ∧ s k0 y ≠ 0} with hU'def
  have hU' : IsOpen U' := isOpen_punct hU (hs k0)
  obtain ⟨M, hM0, hM⟩ := wdb_cut_bdd (n := n) ε hε
  have hannpos : ∀ y ∈ ann (n := n) ε, 0 < nsq s y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0; have h1 := hy.1; rw [h0, norm_zero] at h1; linarith
    by_contra hle
    have h0 : nsq s y = 0 := le_antisymm (not_lt.1 hle) (nsq_nonneg s y)
    apply hy0
    refine hiso y (by simpa using hy.2) fun k => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (s k y))).1 h0 k
      (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this
  have hannU : ann (n := n) ε ⊆ U := fun y hy => hball (by simpa using hy.2)
  have hexpc : ContinuousOn (fun y => Real.exp (-wgt ψ s y)) (ann (n := n) ε) := by
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
    exact (hψ.continuousOn.mono hannU).add (continuousOn_const.mul
      (((nsq_continuousOn hU hs).mono hannU).log fun y hy => (hannpos y hy).ne'))
  obtain ⟨B, hB⟩ := (ann_compact (n := n) ε).exists_bound_of_continuousOn hexpc
  set h : V n → ENNReal := (ann (n := n) ε).indicator fun _ => ENNReal.ofReal (M / c) with hdef
  have hhm : Measurable h := measurable_const.indicator (ann_closed ε).measurableSet
  have hb : ∀ y ∈ U', ∀ ξ : Fin n → ℂ,
      ENNReal.ofReal (‖∑ j, wdb n j (cut ε hε) y * (starRingEnd ℂ) (ξ j)‖ ^ 2) ≤
        h y * ENNReal.ofReal (leviV n (fun w => (wgt ψ s w : ℂ)) y ξ).re := by
    intro y hy ξ
    by_cases hya : y ∈ ann (n := n) ε
    · have hl := wgt_levi hU hψ hs k0 hy.1 hy.2 ξ
      have hp := hpos y (by simpa using hya.2) ξ
      have hcs := norm_pair_sq_le (fun j => wdb n j (cut ε hε) y) ξ
      have hMy := hM y
      rw [hdef, Set.indicator_of_mem hya, ← ENNReal.ofReal_mul (div_nonneg hM0 hc.le)]
      apply ENNReal.ofReal_le_ofReal
      have hξ : 0 ≤ ∑ j, ‖ξ j‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
      calc ‖∑ j, wdb n j (cut ε hε) y * (starRingEnd ℂ) (ξ j)‖ ^ 2
          ≤ (∑ j, ‖wdb n j (cut ε hε) y‖ ^ 2) * ∑ j, ‖ξ j‖ ^ 2 := hcs
        _ ≤ M * ∑ j, ‖ξ j‖ ^ 2 := mul_le_mul_of_nonneg_right hMy hξ
        _ = M / c * (c * ∑ j, ‖ξ j‖ ^ 2) := by field_simp
        _ ≤ M / c * (leviV n (fun w => (wgt ψ s w : ℂ)) y ξ).re :=
            mul_le_mul_of_nonneg_left (hp.trans hl) (div_nonneg hM0 hc.le)
    · have hz : ∀ j, wdb n j (cut ε hε) y = 0 := by
        intro j
        apply wdb_cut_zero
        simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hya
        exact hya
      simp [hz]
  obtain ⟨G, hGd, hest⟩ := hormander_open hU' (epunct e (s k0)) (epunct_smooth hU he (hs k0))
    (epunct_levi hU he hel (hs k0)) (epunct_compact hU he hec he0 (hs k0))
    (wgt ψ s) (wgt_smooth hU hψ hs k0)
    (fun y hy ξ => (hψl y hy.1 ξ).trans (wgt_levi hU hψ hs k0 hy.1 hy.2 ξ))
    (cut ε hε) (cut_contDiff ε hε).contDiffOn h hhm hb
  have hRHS : ∫⁻ y in U', h y * ENNReal.ofReal (Real.exp (-wgt ψ s y)) < ⊤ := by
    calc ∫⁻ y in U', h y * ENNReal.ofReal (Real.exp (-wgt ψ s y))
        ≤ ∫⁻ y, (ann (n := n) ε).indicator
            (fun _ => ENNReal.ofReal (M / c) * ENNReal.ofReal B) y := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
          by_cases hya : y ∈ ann (n := n) ε
          · rw [hdef, Set.indicator_of_mem hya, Set.indicator_of_mem hya]
            have := hB y hya
            rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal this) zero_le
          · rw [hdef, Set.indicator_of_notMem hya, Set.indicator_of_notMem hya, zero_mul]
      _ = ENNReal.ofReal (M / c) * ENNReal.ofReal B * volume (ann (n := n) ε) :=
          lintegral_indicator_const (ann_closed ε).measurableSet _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (ann_compact ε).measure_lt_top
  have hL : ∀ p ∈ U, ∃ ρ > 0, ball p ρ ⊆ U ∧
      ∫⁻ y in ball p ρ \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2) < ⊤ := by
    intro p hp
    obtain ⟨ρ', hρ', hsub'⟩ := Metric.isOpen_iff.1 hU p hp
    have hcb : closedBall p (ρ' / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub'
    refine ⟨ρ' / 2, by positivity, ball_subset_closedBall.trans hcb, ?_⟩
    have hKc : ContinuousOn (fun y => Real.exp (ψ y) * nsq s y ^ n) (closedBall p (ρ' / 2)) :=
      ((Real.continuous_exp.comp_continuousOn hψ.continuousOn).mul
        ((nsq_continuousOn hU hs).pow n)).mono hcb
    obtain ⟨K, hK⟩ := (isCompact_closedBall p (ρ' / 2)).exists_bound_of_continuousOn hKc
    have hSm : MeasurableSet (ball p (ρ' / 2) \ {y | s k0 y = 0}) := by
      have := ((hs k0).continuousOn.mono (ball_subset_closedBall.trans hcb)).isOpen_inter_preimage
        isOpen_ball (isOpen_compl_singleton (x := (0 : ℂ)))
      exact this.measurableSet
    have hSU : ball p (ρ' / 2) \ {y | s k0 y = 0} ⊆ U' :=
      fun y hy => ⟨hcb (ball_subset_closedBall hy.1), hy.2⟩
    have hpt : ∀ y ∈ ball p (ρ' / 2) \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2) ≤
        ENNReal.ofReal 2 + ENNReal.ofReal (2 * |K|) *
          ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
      intro y hy
      have hNp := nsq_pos (hSU hy).2
      have hKy := hK y (ball_subset_closedBall hy.1)
      have hew : Real.exp (wgt ψ s y) = Real.exp (ψ y) * nsq s y ^ n := by
        rw [wgt, Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hNp, mul_comm (Real.log _)]
      have hK' : Real.exp (wgt ψ s y) ≤ |K| := by
        rw [hew]; exact (le_abs_self _).trans (by rw [Real.norm_eq_abs] at hKy; exact hKy.trans (le_abs_self K))
      have hA := sq_le_two (cut ε hε y) (G y)
      have hc1 := cut_norm_le ε hε y
      set A := ‖cut ε hε y - G y‖ ^ 2
      have hAe : 0 ≤ A * Real.exp (-wgt ψ s y) := by positivity
      have hprod : A * Real.exp (-wgt ψ s y) * Real.exp (wgt ψ s y) = A := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h2 : A ≤ |K| * (A * Real.exp (-wgt ψ s y)) := by
        have := mul_le_mul_of_nonneg_left hK' hAe
        rw [hprod] at this; linarith
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hc2 : ‖cut ε hε y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (cut ε hε y)]
      nlinarith
    calc ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0}, ENNReal.ofReal (‖G y‖ ^ 2)
        ≤ ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0}, (ENNReal.ofReal 2 + ENNReal.ofReal (2 * |K|) *
            ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y))) :=
          setLIntegral_mono' hSm hpt
      _ = ENNReal.ofReal 2 * volume (ball p (ρ' / 2) \ {y | s k0 y = 0}) +
            ENNReal.ofReal (2 * |K|) * ∫⁻ y in ball p (ρ' / 2) \ {y | s k0 y = 0},
              ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((measure_mono Set.diff_subset).trans_lt measure_ball_lt_top), ENNReal.mul_lt_top
            ENNReal.ofReal_lt_top ?_⟩
          exact ((lintegral_mono_set hSU).trans hest).trans_lt hRHS
  obtain ⟨F, hFd, hFeq⟩ := ext_glue hU (s k0) G (hs k0) hgn hGd hL
  refine ⟨F, hFd, ?_⟩
  have hnull := zeros_null hU (hs k0) hgn
  have hUsplit : U ⊆ U' ∪ {y | y ∈ U ∧ s k0 y = 0} := fun y hy => by
    by_cases h0 : s k0 y = 0
    · exact Or.inr ⟨hy, h0⟩
    · exact Or.inl ⟨hy, h0⟩
  calc ∫⁻ y in U, ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ)))
      ≤ ∫⁻ y in U' ∪ {y | y ∈ U ∧ s k0 y = 0},
          ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ))) :=
        lintegral_mono_set hUsplit
    _ ≤ (∫⁻ y in U', ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) *
            nsq s y ^ (-(n : ℝ)))) + ∫⁻ y in {y | y ∈ U ∧ s k0 y = 0},
            ENNReal.ofReal (‖cut ε hε y - F y‖ ^ 2 * Real.exp (-ψ y) * nsq s y ^ (-(n : ℝ))) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ y in U', ENNReal.ofReal (‖cut ε hε y - G y‖ ^ 2 * Real.exp (-wgt ψ s y)) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
        refine setLIntegral_congr_fun hU'.measurableSet (fun y hy => ?_)
        rw [hFeq hy, Real.rpow_def_of_pos (nsq_pos hy.2), mul_assoc, ← Real.exp_add]
        congr 3
        simp only [wgt]
        ring
    _ ≤ _ := hest
    _ < ⊤ := hRHS
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem kronSolve : (∀ (r : ℕ) (X : Data E r) (la L : Wt X.Ψ r) (w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r) (bb m η : ℝ), 0 < nd X → IsOrth X x0 → X.IsSec L w0 → (∀ k, X.IsSec L (s k)) → ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0) → 0 ≤ bb → bb < m → 0 < η → (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, m * leviRh X x0 z ξ ≤ leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ - (nd X : ℝ) * leviO X x0 (phla X L) z ξ + leviO X x0 ψ z ξ) → (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, 2 * η * leviO X x0 (phla X L) z ξ ≤ leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ - (nd X : ℝ) * leviO X x0 (phla X L) z ξ + leviO X x0 ψ z ξ) → (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, ξ ≠ 0 → 0 < leviO X x0 (phla X L) z ξ) → w0 x0 ≠ 0 → (∀ k, s k x0 = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => s k (cpt X (x0) z) / w0 (cpt X (x0) z) : V (nd X))) 0).det ≠ 0 → ∃ (ε : ℝ) (χ F : V (nd X) → ℂ), 0 < ε ∧ Metric.closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0 ∧ (∀ z ∈ Metric.closedBall (0 : V (nd X)) (2 * ε), (∀ k, s k (cpt X x0 z) = 0) → z = 0) ∧ Continuous χ ∧ (∀ z, ‖z‖ ≤ ε → χ z = 1) ∧ (∀ z, 2 * ε ≤ ‖z‖ → χ z = 0) ∧ DifferentiableOn ℂ F (OmF X x0) ∧ ∫⁻ z, ENNReal.ofReal (‖χ z - F z‖ ^ 2 * Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z * (∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2) ^ (-(nd X : ℝ))) ∂muF X x0 < ⊤) := by
  intro r X la L w0 s ψ x0 bb m η hn ho hw0 hs hψ hbb hbm hη hm h2 hL hw00 hs0 hdet
  have hU := OntoB.isOpen_OmF X x0
  have h0 := IW.zero_mem_OmF X x0 ho
  have hc0 := IW.cpt_zero X x0
  have hsd : ∀ k, DifferentiableOn ℂ (fun z => s k (cpt X x0 z)) (OmF X x0) :=
    fun k => OntoB.hol_comp X x0 (hs k).1
  have hwd : DifferentiableOn ℂ (fun z => w0 (cpt X x0 z)) (OmF X x0) := OntoB.hol_comp X x0 hw0.1
  set f : V (nd X) → V (nd X) := fun z =>
    (WithLp.toLp 2 fun k => s k (cpt X x0 z) / w0 (cpt X x0 z) : V (nd X)) with hf
  have hfd : DifferentiableAt ℂ f 0 := by
    rw [differentiableAt_euclidean]
    intro k
    have hne : w0 (cpt X x0 0) ≠ 0 := by rw [hc0]; exact hw00
    have h1 := (hsd k).differentiableAt (hU.mem_nhds h0)
    have h2 := (hwd.differentiableAt (hU.mem_nhds h0)).inv hne
    have h3 := h1.mul h2
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [hf, div_eq_mul_inv]
  have hf0 : f 0 = 0 := by
    ext k
    simp [hf, hc0, hs0 k]
  obtain ⟨δ, hδ, hiso⟩ := HE.iso_zero hfd.hasFDerivAt hdet hf0
  obtain ⟨k0, hk0⟩ := HE.coord_ne_of_det (f := f) hn hdet
  have hk0' : ¬ (fun z => s k0 (cpt X x0 z)) =ᶠ[𝓝 0] 0 := by
    intro h
    apply hk0
    filter_upwards [h] with z hz
    have hz' : s k0 (cpt X x0 z) = 0 := hz
    simp [hf, hz']
  have hgn := HE.hgn_of hU (OmFConnStatement_holds r X x0 ho) (hsd k0) h0 hk0'
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  set ε : ℝ := min δ ρ / 4 with hεdef
  have hmin : 0 < min δ ρ := lt_min hδ hρ
  have hε : 0 < ε := by positivity
  have hε1 : 2 * ε ≤ δ := by have := min_le_left δ ρ; linarith
  have hε2 : 2 * ε < ρ := by have := min_le_right δ ρ; linarith
  have hcb : Metric.closedBall (0 : V (nd X)) (2 * ε) ⊆ OmF X x0 :=
    (Metric.closedBall_subset_ball hε2).trans hball
  have hiso' : ∀ z ∈ Metric.closedBall (0 : V (nd X)) (2 * ε),
      (∀ k, s k (cpt X x0 z) = 0) → z = 0 := by
    intro z hz hsz
    refine hiso z (Metric.closedBall_subset_closedBall hε1 hz) ?_
    ext k
    simp [hf, hsz k]
  have hW := KronSolve.weight_contDiffOn X la L ψ x0 bb hψ
  have hWpos : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, ξ ≠ 0 →
      0 < (leviV (nd X) (fun w => ((KronSolve.weight X la L ψ x0 bb w : ℝ) : ℂ)) z ξ).re := by
    intro z hz ξ hξ
    rw [KronSolve.levi_weight X la L ψ x0 bb hψ hz ξ]
    have a1 := hm z hz ξ
    have a2 := h2 z hz ξ
    have a3 := hL z hz ξ hξ
    set Q := leviO X x0 (phla X la) z ξ - leviDens X x0 z ξ -
      (nd X : ℝ) * leviO X x0 (phla X L) z ξ + leviO X x0 ψ z ξ
    set R := leviRh X x0 z ξ
    have hQ : 0 < Q := lt_of_lt_of_le (by positivity) a2
    have hm0 : 0 < m := lt_of_le_of_lt hbb hbm
    have : 0 < m * (Q - bb * R) := by
      have b1 : 0 < (m - bb) * Q := mul_pos (by linarith) hQ
      have b2 : 0 ≤ bb * (Q - m * R) := mul_nonneg hbb (by linarith)
      nlinarith
    exact (mul_pos_iff_of_pos_left hm0).1 this
  have hWnn : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ (leviV (nd X) (fun w => ((KronSolve.weight X la L ψ x0 bb w : ℝ) : ℂ)) z ξ).re := by
    intro z hz ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp [leviV]
    · exact (hWpos z hz ξ hξ).le
  obtain ⟨c, hc, hunif⟩ := HE.levi_unif hU hW (isCompact_closedBall (0 : V (nd X)) (2 * ε)) hcb
    (fun z hz => hWpos z (hcb hz))
  have he : ContDiffOn ℝ ∞ (eF X x0) (OmF X x0) :=
    fun z hz => (ExF.eF_contDiffAt X x0 ho hz).contDiffWithinAt
  have hel : ∀ y ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ (leviV (nd X) (fun w => ((eF X x0 w : ℝ) : ℂ)) y ξ).re := by
    intro y hy ξ
    have e1 : (fun y : V (nd X) => ((eF X x0 y : ℝ) : ℂ)) =
        fun y => ((rhF X x0 y + Real.log (1 + ‖y‖ ^ 2) : ℝ) : ℂ) := rfl
    rw [e1, Y.LocalMaximumSecondDerivative.leviV_ofReal_add
      ((ExF.rhF_contDiffAt X x0 ho hy).of_le HE.two_le_inf)
      (ExF.T_cd.contDiffAt.of_le HE.two_le_inf) ξ, Complex.add_re]
    exact add_nonneg (ExF.levi_rhF_nonneg X x0 ho hy ξ) (ExF.leviT_nonneg _ ξ)
  have he0 : ∀ y ∈ OmF X x0, 0 ≤ eF X x0 y := fun y hy =>
    add_nonneg (ExF.rhF_nonneg X x0 ho hy) (Real.log_nonneg (by nlinarith [sq_nonneg ‖y‖]))
  obtain ⟨F, hFd, hF⟩ := HE.interp_euclid hU (eF X x0) he hel (ExF.isCompact_subF X x0 ho) he0
    (fun k w => s k (cpt X x0 w)) hsd k0 hgn (KronSolve.weight X la L ψ x0 bb) hW hWnn ε hε hcb hiso'
    c hc hunif
  refine ⟨ε, HE.cut ε hε, F, hε, hcb, hiso', (HE.cut_contDiff ε hε).continuous,
    fun z hz => HE.cut_one ε hε hz, fun z hz => HE.cut_zero ε hε hz, hFd, ?_⟩
  refine lt_of_eq_of_lt ?_ hF
  unfold muF
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (OntoC.measurable_densF X x0)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (OntoB.densF_pos hz).le, KronSolve.integrand_eq X la L ψ x0 bb s _ hz]
end GlobalTheory
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.InterpolationClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem kronHolPsi : KronHolPsiStatement (E := E) :=
  GlobalTheory.KronAssembly.kronHolPsi_of
    GlobalTheory.FrameMeasureClosed.measure_statements.2.2.2
    (GlobalTheory.OrbitCoord.det_fderiv_ne_zero_orbit GlobalTheory.FrameMeasureClosed.measure_statements.1)
    (GlobalTheory.KronMetric.kronMetric GlobalTheory.NormFactor.nfac_transform)
    GlobalTheory.kronSolve
    (GlobalTheory.KronOff.vanish_off GlobalTheory.FrameMeasureClosed.measure_statements.2.1
      GlobalTheory.vanishAtS_holds GlobalTheory.NormFactor.nfac_transform)
    (GlobalTheory.KronValue.value_and_integrability GlobalTheory.vanishAtS_holds)
end GlobalTheory.InterpolationClosed
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem bchar_ne_zero_of_mem_bor_torus_haar_measure (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r)
    {b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hb : b ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r) : _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la b ≠ 0 := by
  intro h
  have hmul := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.bchar_mul X la hb (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF_mem X hb)
  rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_invF X hb, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.bchar_oneF X la, h, zero_mul] at hmul
  exact one_ne_zero hmul
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem continuousAt_bchar_of_ne_zero (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r)
    {b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hb : _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la b ≠ 0) :
    ContinuousAt (fun c : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r => _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la c) b := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar at hb ⊢
  refine tendsto_finset_prod _ fun τ _ => tendsto_finset_prod _ fun i _ => ?_
  have hne : b τ i i ≠ 0 ∨ 0 ≤ la τ i := by
    by_cases h0 : la τ i = 0
    · exact Or.inr h0.ge
    · left
      intro hz
      apply hb
      refine Finset.prod_eq_zero (Finset.mem_univ τ) (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [hz, zero_zpow _ h0]
  have hc : Continuous fun c : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r => c τ i i :=
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_apply τ))
  exact hc.continuousAt.zpow₀ _ hne
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem rmul_lact_comm {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ : GL (Fin r) E)
    (x b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) : _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) b = _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b) := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul _root_.ReciprocityTheory.ChartRestriction.G.FD.lact
  funext τ
  exact Matrix.mul_assoc ((γ : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ)
    (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat b τ)
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem cpt_lact_eq_lact_cpt {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ : GL (Fin r) E)
    (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) (z : _root_.ReciprocityTheory.L2DbarEstimates.V (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X)) :
    _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) z = _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z) := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt
  exact rmul_lact_comm X γ x _
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem differentiable_lact' (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ : GL (Fin r) E) :
    Differentiable ℂ (fun x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r => _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) := by
  refine differentiable_pi.2 fun τ => differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_
  simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.lact, _root_.ReciprocityTheory.ChartRestriction.G.FD.mat, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem isOrth_lact_of_isOrth {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ)
    {x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hx : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x) : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth at hx ⊢
  intro τ
  rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.gram_lact X hγ]
  exact hx τ
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem lact_lact_eq_lact_mul' (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ δ : GL (Fin r) E) (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) :
    _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact δ x) = _root_.ReciprocityTheory.ChartRestriction.G.FD.lact (γ * δ) x := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.lact
  funext τ
  show ((γ : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) *
      (((δ : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) * _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ) =
      (((γ * δ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) * _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, Units.val_mul]
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem lact_one_apply (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) :
    _root_.ReciprocityTheory.ChartRestriction.G.FD.lact (1 : GL (Fin r) E) x = x := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.lact
  funext τ
  show (((1 : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) * _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ =
      _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem norm_chi_eq_one_of_mem_gamma {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r)
    {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) : ‖X.χ la γ‖ = 1 := by
  obtain ⟨n, hn, h⟩ := X.χ_fin la
  have hpow : ‖X.χ la γ‖ ^ n = 1 := by rw [← norm_pow, h γ hγ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 hpow
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.GlobalTheory.PoinHol.poin_summable_isBddSec :
    (∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (ι : Type) (U : Set H) (f : ι → H → ℂ) (u : ι → ℝ), IsOpen U → (∀ i, DifferentiableOn ℂ (f i) U) → Summable u → (∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) → DifferentiableOn ℂ (fun x => ∑' i, f i x) U) → (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.NfacRmulStatement (E := E) ∧ _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.NfacLactStatement (E := E) ∧ _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.PnormInvStatement (E := E)) → (∀ (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (κ : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℝ) (P : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℂ), _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsBEq X la P → (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ X.dom, ∑' γ : X.Γ, ENNReal.ofReal (Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x))) ≤ C) → (∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → ∀ z : _root_.ReciprocityTheory.L2DbarEstimates.V (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X), ‖z‖ < ρ → _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z ∈ X.dom ∧ ‖P (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z)‖ ≤ C * Real.sqrt (κ x)) → (∀ x ∈ X.dom, Summable fun γ : X.Γ => ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)‖) ∧ X.IsBddSec la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P)) := by
  intro hWeier hstat r X la κ P hP hκsum hloc
  have hPnorm := hstat.2.2
  obtain ⟨ρ, C, hρ, hl⟩ := hloc
  obtain ⟨C₁, hC₁, hC₁b⟩ := hκsum
  have hsq : ∀ x ∈ X.dom, Summable (fun γ : X.Γ => Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x))) ∧
      ∑' γ : X.Γ, Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)) ≤ C₁.toReal := by
    intro x hx
    have hne : ∑' γ : X.Γ, ENNReal.ofReal (Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x))) ≠ ⊤ :=
      ((hC₁b x hx).trans_lt hC₁).ne
    have hS := ENNReal.summable_toReal hne
    simp only [ENNReal.toReal_ofReal, Real.sqrt_nonneg] at hS
    refine ⟨hS, ?_⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hC₁.ne,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.sqrt_nonneg _) hS]
    exact hC₁b x hx
  have horth : ∀ x, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → ∀ γ : X.Γ,
      ‖P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)‖ ≤ max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)) := by
    intro x hx γ
    have h := (hl _ (isOrth_lact_of_isOrth X γ.2 hx) 0 (by rwa [norm_zero])).2
    rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IW.cpt_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hlocal : ∀ x ∈ X.dom, ∃ t : Set (_root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), IsOpen t ∧ x ∈ t ∧ t ⊆ X.dom ∧
      ∃ u : X.Γ → ℝ, Summable u ∧
        ∀ γ : X.Γ, ∀ y ∈ t, ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 y)‖ ≤ u γ := by
    intro x hx
    have hb : _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r := _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf_mem X hx
    have hx'o : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)) := _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.ortho_bOf X hx
    have hx'd : _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x) ∈ X.dom := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_rmul X hx hb
    have hc : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x) ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF_mem X hb
    have hxc : x = _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)) 0)
        (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)) := by
      rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IW.cpt_zero, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_assoc, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_invF X hb, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_oneF]
    obtain ⟨D⟩ := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.luData_of _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.lu_holds X _ hx'o
    have huniq := D.uniq 0 (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IW.zero_mem_OmF X _ hx'o) _ hc
    rw [← hxc] at huniq
    have hcell : x ∈ _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.cell D := ⟨hx, huniq.1⟩
    have hmem : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.cell D ∈ 𝓝 x := (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.isOpen_cell D).mem_nhds hcell
    have hzc : ContinuousAt D.zOf x := (D.hz.differentiableAt hmem).continuousAt
    have hbc : ContinuousAt D.bOf x := (D.hb.differentiableAt hmem).continuousAt
    have hchar : ContinuousAt (fun y => _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (D.bOf y)) x := by
      have h := continuousAt_bchar_of_ne_zero X la (bchar_ne_zero_of_mem_bor_torus_haar_measure X la hc)
      rw [← huniq.2.2] at h
      exact h.comp hbc
    have h1 : ∀ᶠ y in 𝓝 x, ‖D.zOf y‖ < ρ := by
      filter_upwards [hzc.eventually (Metric.ball_mem_nhds (D.zOf x) hρ)] with y hy
      rwa [huniq.2.1, dist_zero_right] at hy
    have h2 : ∀ᶠ y in 𝓝 x,
        ‖_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (D.bOf y)‖ < ‖_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))‖ + 1 := by
      filter_upwards [hchar.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy
      rw [dist_eq_norm, huniq.2.2] at hy
      have := norm_sub_norm_le (_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (D.bOf y)) (_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))
      linarith
    obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 ((Filter.eventually_of_mem hmem fun y hy => hy).and (h1.and h2))
    refine ⟨t, hto, hxt, fun y hy => (ht y hy).1.1, fun γ =>
      (‖_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))‖ + 1) *
        (max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))))),
      ((hsq _ hx'd).1.mul_left _).mul_left _, ?_⟩
    intro γ y hy
    obtain ⟨⟨hyd, hyΔ⟩, hyz, hyb⟩ := ht y hy
    obtain ⟨-, hbB, hsplit⟩ := D.split y hyd hyΔ
    have hl' := hl _ (isOrth_lact_of_isOrth X γ.2 hx'o) (D.zOf y) hyz
    rw [cpt_lact_eq_lact_cpt] at hl'
    rw [norm_mul, norm_inv, norm_chi_eq_one_of_mem_gamma X la γ.2, inv_one, one_mul, hsplit,
      ← rmul_lact_comm, hP.2 _ hl'.1 _ hbB, norm_mul]
    exact mul_le_mul hyb.le (hl'.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _))) (norm_nonneg _) (by positivity)
  have hsumm : ∀ x ∈ X.dom, Summable fun γ : X.Γ => ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)‖ := by
    intro x hx
    obtain ⟨t, -, hxt, -, u, hu, hbd⟩ := hlocal x hx
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => hbd γ x hxt) hu
  have hdiff : DifferentiableOn ℂ (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P) X.dom := by
    intro x hx
    obtain ⟨t, hto, hxt, htd, u, hu, hbd⟩ := hlocal x hx
    have h := hWeier (_root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) X.Γ t (fun γ y => (X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 y)) u hto
      (fun γ => ((hP.1.comp (differentiable_lact' X γ.1).differentiableOn
        (fun y hy => _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_lact X γ.2 (htd hy))).const_mul _)) hu hbd
    exact ((h x hxt).differentiableAt (hto.mem_nhds hxt)).differentiableWithinAt
  have hrmul : ∀ x ∈ X.dom, ∀ b ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r,
      _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b) = _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la b * _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P x := by
    intro x hx b hb
    unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin
    rw [← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [← rmul_lact_comm, hP.2 _ (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_lact X γ.2 hx) b hb]
    ring
  have hlact : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom,
      _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) = X.χ la γ * _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P x := by
    intro γ0 hγ0 x hx
    unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin
    rw [← tsum_mul_left]
    conv_rhs => rw [← (Equiv.mulRight (⟨γ0, hγ0⟩ : X.Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Subgroup.coe_mk]
    rw [lact_lact_eq_lact_mul', X.χ_mul la γ γ.2 γ0 hγ0, mul_inv]
    have h0 := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IC.chi_ne_zero X la hγ0
    calc _ = X.χ la γ0 * (X.χ la γ0)⁻¹ *
          ((X.χ la γ)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact ((γ : GL (Fin r) E) * γ0) x)) := by
          rw [mul_inv_cancel₀ h0, one_mul]
      _ = _ := by ring
  have hsec : X.IsSec la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P) := ⟨hdiff, hrmul, hlact⟩
  refine ⟨hsumm, hsec, max C 0 * C₁.toReal, fun x hx => ?_⟩
  have hb := _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf_mem X hx
  have hinv := hPnorm r X la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P) hsec 1 X.Γ.one_mem x hx _ hb
  rw [lact_one_apply] at hinv
  rw [← hinv, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IC.pnorm_orth X la _ (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.ortho_bOf X hx)]
  have hx'd : _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x) ∈ X.dom := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_rmul X hx hb
  obtain ⟨hS, hSle⟩ := hsq _ hx'd
  have hle : ∀ γ : X.Γ, ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))‖ ≤
      max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))) := by
    intro γ
    rw [norm_mul, norm_inv, norm_chi_eq_one_of_mem_gamma X la γ.2, inv_one, one_mul]
    exact horth _ (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.ortho_bOf X hx) γ
  calc ‖_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))‖
      ≤ ∑' γ : X.Γ, ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))‖ :=
        norm_tsum_le_tsum_norm (hsumm _ hx'd)
    _ ≤ ∑' γ : X.Γ, max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))) :=
        Summable.tsum_le_tsum hle (hsumm _ hx'd) (hS.mul_left _)
    _ = max C 0 * ∑' γ : X.Γ, Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))) :=
        tsum_mul_left
    _ ≤ max C 0 * C₁.toReal := mul_le_mul_of_nonneg_left hSle (le_max_right _ _)
end GlobalTheory.PoinHol
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PoincareClosed
theorem unfold_poincare_onto :
    (∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ FF, IsFundSet X x0 FF → ∀ ψ : Frame X.Ψ r → ℝ≥0∞, Measurable ψ → (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ (rmul x b) = ψ x) → ∫⁻ z, ψ (cpt X x0 z) ∂muF X x0 = ∫⁻ z in FF, ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) ∂muF X x0) ∧ (KaUnfoldStatement (E := E)) ∧ (PairUnfoldStatement (E := E)) ∧ (PoinStatement (E := E)) ∧ (OntoStatement (E := E)) := by
  obtain ⟨-, hMeas, -, hExt⟩ := GlobalTheory.FrameMeasureClosed.measure_statements (E := E)
  have hUnf := GlobalTheory.Unfold.lintegral_unfold (E := E) hMeas
  have hκ := GlobalTheory.kaFrame (E := E) GlobalTheory.FramePotential.frame_potential_basic
    GlobalTheory.MinorRatioNear.minorRatio_near (GlobalTheory.FrameSumBound.frame_sum_bound GlobalTheory.grpSep)
  have hKa : KaUnfoldStatement (E := E) := GlobalTheory.kaUnfold_of_unfold_of_kappa hUnf hκ
  have hPair : PairUnfoldStatement (E := E) :=
    GlobalTheory.PairUnfold.pairUnfold_of_unfold (GlobalTheory.UnfoldComplex.unfold_integral hUnf) hKa
  have hN := GlobalTheory.NormFactor.nfac_transform (E := E)
  have hPoin : PoinStatement (E := E) :=
    GlobalTheory.PoincareAssembly.poinStatement_of hκ
      (GlobalTheory.PointSup.pointSup hMeas GlobalTheory.OrthNear.orthNear hN)
      (GlobalTheory.norm_le_sqrt_weight_near_orthonormal hMeas GlobalTheory.OrthNear.orthNear hN)
      (GlobalTheory.PoinHol.poin_summable_isBddSec GlobalTheory.differentiableOn_tsum_of_norm_le hN)
      (GlobalTheory.poincare_sqIntegrable_fundSet hUnf)
  exact ⟨hUnf, hKa, hPair, hPoin,
    onto_of hPoin hExt RhGradFStatement_holds exhaustG_holds hKa hPair bigCellStatement_holds
      OmFConnStatement_holds⟩
end GlobalTheory.PoincareClosed
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.InterpolationClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem interp : InterpStatement (E := E) :=
  interp_of GlobalTheory.PoincareClosed.unfold_poincare_onto.2.2.2.1 kronHolPsi
end GlobalTheory.InterpolationClosed
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.InterpolationClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem interpC : InterpCStatement (E := E) :=
  GlobalTheory.InterpC.main GlobalTheory.PoincareClosed.unfold_poincare_onto.2.2.2.1 kronHolPsi
end GlobalTheory.InterpolationClosed
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.InterpolationClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution :
    (KronHolPsiStatement (E := E)) ∧ (InterpStatement (E := E)) ∧ (InterpCStatement (E := E)) := by
  exact ⟨kronHolPsi, interp, interpC⟩
