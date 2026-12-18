-- Prove2me | solution 1 for GlobalTheory.ArDegIndep.MixLimit.mixed_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:01:49.177851+00:00
-- url     : https://prove2.me/submissions/1cd7c9b6-4f0e-411e-ab03-f362ccc21e67

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncationStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionLogGrowthStatement
import Definitions.hex_cf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialPshLimitStatement
import Definitions.hex_41.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionConvergesLocallyStatement
import Definitions.hex_80.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralDifferenceZero
import Theorems.hex_68.hex_5d.Thm_GlobalTheory_ArDegIndep_MixLimit_int_tendsto_zero
import Theorems.hex_b6.hex_45.Thm_GlobalTheory_ArDegIndep_MixLimit_comb_c1
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_66.hex_bd.Thm_Formalism_LatticeIndexTer_one_le_log
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_23.hex_5b.Thm_GlobalTheory_DetExtendZero_comb_one
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_LogDescent_key
import Theorems.hex_7a.hex_a9.Thm_GlobalTheory_Mean4O_InterpFam_comb_one
import Theorems.hex_fe.hex_31.Thm_GlobalTheory_Mean4O_InterpFam_exists_lvBd
import Theorems.hex_3a.hex_51.Thm_GlobalTheory_Mean4O_InterpFam_lv_zero
import Theorems.hex_c0.hex_24.Thm_GlobalTheory_Mean4O_InterpFam_one_le_log
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_e1.hex_82.Thm_GlobalTheory_T_fibre_size_and_range_bound
import Theorems.hex_6a.hex_fa.Thm_GlobalTheory_T_green_correction_converges_locally
import Theorems.hex_16.hex_11.Thm_GlobalTheory_T_green_correction_log_growth
import Theorems.hex_ee.hex_3f.Thm_GlobalTheory_T_mixed_integral_tail_bound_exists
import Theorems.hex_20.hex_47.Thm_GlobalTheory_T_poincare_potential_psh_limit
import Theorems.hex_34.hex_96.Thm_GlobalTheory_T_smooth_potential_truncation
import Theorems.hex_f1.hex_2d.Thm_GlobalTheory_TorsionUnique_HasDeg_sub
import Theorems.hex_88.hex_2e.Thm_GlobalTheory_TripleProd_LocZero_sub
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.MixLimit
open GlobalTheory.Mean4O.InterpFam
namespace GlobalTheory.ArDegIndep.MixLimit
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun D O A T H h => ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ B : ℝ, 2 ≤ B → ∀ u : Wt O.Y, (∀ τ, StrictAnti (u τ)) → ∀ (c : O.Y.Comp) (i : ℕ), i ≤ dimY O.Y → Tendsto (fun R : ℝ => (T.M c).int (fun k : Fin (dimY O.Y) => (T.K B c).c1 (if (k : ℕ) < i then T.L B c u + (T.K B c).ar ((T.F c).phR R u) else T.L B c u + (T.K B c).ar (psiOf h x' R u c))) ((T.F c).phR R u - psiOf h x' R u c)) atTop (𝓝 0) := by
  intro hP2 hPH D O hcore hf A T H h x' B _ u hu c i _
  obtain ⟨hSize, hInR⟩ := GlobalTheory.T.fibre_size_and_range_bound hP2 hPH D O hcore hf A T H h c
  have hDomL : DomL O.Y.j u := fun τ a b hab _ => (hu τ (show a < b by rw [Fin.lt_def]; omega)).le
  obtain ⟨-, -, -, C₁, hC₁⟩ := hSize
  obtain ⟨C₂, hC₂⟩ := GlobalTheory.T.green_correction_log_growth hP2 hPH D O hcore hf A T H h x' c
  choose b p hbp Cr hCr using hInR
  choose b' p' hbp' t' ht' using GlobalTheory.T.poincare_potential_psh_limit hP2 hPH D O hcore hf A T H h x' c u hu
  have smψ : ∀ R : ℝ, 2 ≤ R → (T.M c).Smooth (psiOf h x' R u c) := fun R hR =>
    GlobalTheory.T.smooth_potential_truncation hP2 hPH D O hcore hf A T H h x' R hR u c
  have smφ : ∀ R : ℝ, 2 ≤ R → (T.M c).Smooth ((T.F c).phR R u) := fun R hR σ => ((hCr σ) u R hR).1
  have hlogr : ∀ σ (x : (T.M c).X σ), x ∉ (T.M c).Z σ → 0 ≤ Real.log ((T.M c).r σ x) := fun σ x hx =>
    zero_le_one.trans (one_le_log ((T.M c).bd σ).2.2.2.2.2.1 hx)
  have bφ : ∀ R : ℝ, 2 ≤ R → ∀ σ x, x ∉ (T.M c).Z σ →
      |(T.F c).phR R u σ x| ≤ |C₁| * ‖u‖ * Real.log ((T.M c).r σ x) := fun R hR σ x hx =>
    ((hC₁ u σ x hx).2 R hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (hlogr σ x hx))
  have bψ : ∀ R : ℝ, 2 ≤ R → ∀ σ x, x ∉ (T.M c).Z σ →
      |psiOf h x' R u c σ x| ≤ |C₂| * ‖u‖ * Real.log ((T.M c).r σ x) := fun R hR σ x hx =>
    (hC₂ u σ x hx R hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (hlogr σ x hx))

  have key : ∀ σ, ∃ K₁ : ℝ, ∀ K, K₁ ≤ K → ∀ R : ℝ, 2 ≤ R →
      Comb ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ) K
        ((T.F c).th u σ + (LocPot.ofFun fun _ => (0 : ℝ)).rsmul 0 + LocPot.ofFun ((T.F c).phR R u σ)) := by
    intro σ
    have hbd := (T.M c).bd σ
    obtain ⟨K₀, hK₀, hth⟩ := exists_lvBd hbd.2.2.1 hbd.2.2.2.1 (T.th_pot c u σ)
    have h0 : ((T.M c).A σ).Smooth fun _ => (0 : ℝ) := fun _ => contDiffOn_const
    obtain ⟨K₁, hK₁⟩ := comb_one hbd (isPotential_ofFun _ _ h0) (fun _ j y _ w => (lv_zero (A := (T.M c).A σ) j y w).ge) (hbp σ) K₀
      (|C₁| * ‖u‖) (|Cr σ| * ‖u‖) hK₀ (by positivity) (by positivity)
    refine ⟨K₁, fun K hK R hR => hK₁ K hK _ _ _ (T.th_pot c u σ) hth (smφ R hR σ) (bφ R hR σ)
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (((hCr σ) u R hR).2.1 hDomL) 0
      ⟨le_rfl, zero_le_one⟩⟩
  have key' : ∀ σ, ∃ K₁ : ℝ, ∀ K, K₁ ≤ K → ∀ᶠ R in atTop,
      Comb ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ) K
        ((T.F c).th u σ + (LocPot.ofFun fun _ => (0 : ℝ)).rsmul 0 + LocPot.ofFun (psiOf h x' R u c σ)) := by
    intro σ
    have hbd := (T.M c).bd σ
    obtain ⟨K₀, hK₀, hth⟩ := exists_lvBd hbd.2.2.1 hbd.2.2.2.1 (T.th_pot c u σ)
    have h0 : ((T.M c).A σ).Smooth fun _ => (0 : ℝ) := fun _ => contDiffOn_const
    obtain ⟨K₁, hK₁⟩ := comb_one hbd (isPotential_ofFun _ _ h0) (fun _ j y _ w => (lv_zero (A := (T.M c).A σ) j y w).ge) (hbp' σ) K₀
      (|C₂| * ‖u‖) |t' σ| hK₀ (by positivity) (abs_nonneg _)
    refine ⟨K₁, fun K hK => ?_⟩
    filter_upwards [ht' σ, eventually_ge_atTop 2] with R hR hR2
    exact hK₁ K hK _ _ _ (T.th_pot c u σ) hth (smψ R hR2 σ) (bψ R hR2 σ) (le_abs_self _) hR 0 ⟨le_rfl, zero_le_one⟩
  choose K₁ hK₁ using key
  choose K₂ hK₂ using key'
  set K : ℝ := ∑ σ, (|K₁ σ| + |K₂ σ|) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun σ _ => by positivity
  have hle : ∀ σ, |K₁ σ| + |K₂ σ| ≤ K := fun σ =>
    Finset.single_le_sum (f := fun σ => |K₁ σ| + |K₂ σ|) (fun _ _ => by positivity) (Finset.mem_univ σ)
  have hle1 : ∀ σ, K₁ σ ≤ K := fun σ => by linarith [le_abs_self (K₁ σ), abs_nonneg (K₂ σ), hle σ]
  have hle2 : ∀ σ, K₂ σ ≤ K := fun σ => by linarith [le_abs_self (K₂ σ), abs_nonneg (K₁ σ), hle σ]
  refine int_tendsto_zero (T.M c) K hK0
    (fun σ => GlobalTheory.T.mixed_integral_tail_bound_exists _ _ ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ) ((T.M c).bd σ) K) _ _
    ((|C₁| + |C₂|) * ‖u‖) (by positivity) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, Filter.eventually_all.2 fun σ => hK₂ σ K (hle2 σ)] with R hR hψ
    intro k σ
    split_ifs
    · exact comb_c1 T B c u _ (smφ R hR) σ (hK₁ σ K (hle1 σ) R hR)
    · exact comb_c1 T B c u _ (smψ R hR) σ (hψ σ)
  · filter_upwards [eventually_ge_atTop 2] with R hR
    intro σ
    exact st_smooth_continuous _ (fun l => ContDiffOn.sub (smφ R hR σ l) (smψ R hR σ l))
  · filter_upwards [eventually_ge_atTop 2] with R hR
    intro σ x hx
    show |(T.F c).phR R u σ x - psiOf h x' R u c σ x| ≤ _
    refine (abs_sub _ _).trans ?_
    have := bφ R hR σ x hx
    have := bψ R hR σ x hx
    nlinarith
  · intro ℓ δ hδ
    have hS : Tendsto (fun R : ℝ => (∑ σ, |Cr σ|) * ‖u‖ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [GlobalTheory.T.green_correction_converges_locally hP2 hPH D O hcore hf A T H h x' c u ℓ (δ / 2) (by positivity),
      (tendsto_order.1 hS).2 (δ / 2) (by positivity), eventually_ge_atTop (max 2 (ℓ ^ 2))] with R hψ hR hR2
    intro σ x hx hr
    have hR2' : 2 ≤ R := (le_max_left _ _).trans hR2
    have hsq : (T.M c).r σ x ≤ Real.sqrt R := by
      refine hr.trans ((le_abs_self ℓ).trans ?_)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hR2)
    have e1 := ((hCr σ) u R hR2').2.2 x hx |>.2 hsq
    have e2 := hψ σ x hx hr
    have hR0 : 0 < R := by linarith
    have e3 : Cr σ * ‖u‖ / R ≤ (∑ σ, |Cr σ|) * ‖u‖ / R := by
      gcongr
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun σ => |Cr σ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ σ))
    show |(T.F c).phR R u σ x - psiOf h x' R u c σ x| ≤ δ
    have : (T.F c).phR R u σ x - psiOf h x' R u c σ x =
        ((T.F c).phR R u σ x - (T.F c).ph u σ x) - (psiOf h x' R u c σ x - (T.F c).ph u σ x) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
end GlobalTheory.ArDegIndep.MixLimit
