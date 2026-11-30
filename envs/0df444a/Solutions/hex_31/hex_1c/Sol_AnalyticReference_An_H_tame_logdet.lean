-- Prove2me | solution 1 for AnalyticReference.An.H.tame_logdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:25:30.989316+00:00
-- url     : https://prove2.me/submissions/050b08f2-d0f6-4c3e-9435-5dd5e2e32349

import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Definitions.hex_8b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPuncturedStatement
import Definitions.hex_7a.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBoundStatement
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_4e.hex_da.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogdet
import Theorems.hex_fb.hex_d3.Thm_AnalyticReference_An_H_contDiffAt_logdet
import Theorems.hex_8b.hex_77.Thm_AnalyticReference_An_H_one_le_logR
import Theorems.hex_42.hex_74.Thm_AnalyticReference_An_H_one_le_log_logR
import Theorems.hex_b5.hex_f7.Thm_AnalyticReference_An_H_tame_of
import Theorems.hex_ce.hex_8f.Thm_AnalyticReference_An_ge_of_inv_le
import Theorems.hex_b5.hex_40.Thm_AnalyticReference_An_le_of_inv_ge
import Theorems.hex_66.hex_a1.Thm_AnalyticReference_An_logdet_inv
import Theorems.hex_b8.hex_dc.Thm_AnalyticReference_An_logdet_mono
import Theorems.hex_90.hex_ef.Thm_AnalyticReference_An_logdet_smul_one
import Theorems.hex_d6.hex_0b.Thm_AnalyticReference_An_norm_entry_le
import Theorems.hex_f9.hex_5a.Thm_AnalyticReference_An_posDef_of_inv_ge
import Theorems.hex_c7.hex_91.Thm_AnalyticReference_An_posDef_smul_one
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_c2.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_contDiff_uncentre
import Theorems.hex_1f.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_uncentre_mem_ball
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_T_gram_matrix_sub_scalar_posSemidef
import Theorems.hex_c6.hex_d7.Thm_GlobalTheory_T_period_gram_comparison_bound
import Theorems.hex_8f.hex_1d.Thm_GlobalTheory_T_period_gram_smooth_punctured
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology Matrix
open scoped ComplexOrder
variable {n a : ℕ}
namespace AnalyticReference.An.H
theorem _root_.solution {a₀ k r : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a₀ k Λ)
    (U : Fin r → (Fin n → ℂ) → Fin k → ℂ) (π : Equiv.Perm (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : ∀ j, DifferentiableOn ℂ (U j) (Metric.ball 0 1)) (hli : LinearIndependent ℂ fun j => U j 0)
    (ha : ∀ i : Fin n, (i : ℕ) < a₀ → ((π.symm i : Fin n) : ℕ) < a) :
    Tame a fun t => Real.log (HodgeMetric.periodGram L U (HodgeMetric.uncentre 0 ρ π t)).det.re := by
  classical
  obtain ⟨ε, c, C, hε, hερ, hc, hC, hB⟩ := GlobalTheory.T.period_gram_comparison_bound n a₀ k r a Λ L U 0 π ρ hρ hρ1 hU hli
    (fun i hi => ⟨ha i hi, rfl⟩)
  set G : (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ :=
    fun y => HodgeMetric.periodGram L U (HodgeMetric.uncentre 0 ρ π y) with hGdef
  have hpunct : ∀ y : Fin n → ℂ, ‖y‖ < ε → (∀ i : Fin n, (i : ℕ) < a → y i ≠ 0) →
      HodgeMetric.uncentre 0 ρ π y ∈ Flat.punct n a₀ 1 := by
    intro y hy hy0
    refine ⟨HodgeMetric.uncentre_mem_ball hρ π (by simpa using hy.trans_le hερ), ?_⟩
    intro i hi
    simp only [HodgeMetric.uncentre, Pi.zero_apply, sub_zero]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hρ.ne')) (hy0 _ (ha i hi))
  have hB' : ∀ y : Fin n → ℂ, ‖y‖ < ε → ‖y‖ < 1 → (∀ i : Fin n, (i : ℕ) < a → y i ≠ 0) →
      ((G y)⁻¹ - (c : ℂ) • 1).PosSemidef ∧ (((C * logR a y : ℝ) : ℂ) • 1 - (G y)⁻¹).PosSemidef ∧
      ∀ p q, ‖fderiv ℝ (fun y' => G y' p q) y‖ ≤ C * Real.exp (logR a y / 2) := by
    intro y hy hy1 hy0
    exact hB y (by simpa using hy) hy1 (hpunct y hy hy0)
  have hPD : ∀ y : Fin n → ℂ, ‖y‖ < ε → ‖y‖ < 1 → (∀ i : Fin n, (i : ℕ) < a → y i ≠ 0) →
      (G y).PosDef := fun y hy hy1 hy0 => posDef_of_inv_ge hc (hB' y hy hy1 hy0).1
  have hentry : ∀ y : Fin n → ℂ, ‖y‖ < ε → (∀ i : Fin n, (i : ℕ) < a → y i ≠ 0) →
      ∀ p q, ContDiffAt ℝ (⊤ : ℕ∞) (fun u => G u p q) y := by
    intro y hy hy0 p q
    exact (GlobalTheory.T.period_gram_smooth_punctured n a₀ k r Λ L U hU p q _ (hpunct y hy hy0)).comp y
      (HodgeMetric.contDiff_uncentre 0 ρ π).contDiffAt
  have hgood : ∀ y : Fin n → ℂ, ‖y‖ < ε → ‖y‖ < 1 → (∀ i : Fin n, (i : ℕ) < a → y i ≠ 0) →
      ∀ᶠ z in 𝓝 y, ‖z‖ < ε ∧ ‖z‖ < 1 ∧ ∀ i : Fin n, (i : ℕ) < a → z i ≠ 0 := by
    intro y hy hy1 hy0
    refine (continuous_norm.continuousAt.eventually_lt continuousAt_const hy).and
      ((continuous_norm.continuousAt.eventually_lt continuousAt_const hy1).and ?_)
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : (i : ℕ) < a
    · have hc' : ContinuousAt (fun z : Fin n → ℂ => z i) y := (continuous_apply i).continuousAt
      filter_upwards [hc'.eventually_ne (hy0 i hi)] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hi
  refine tame_of (C₁ := r * (|Real.log c| + |Real.log C| + 1))
    (C₂ := 3 * r ^ 4 * (max 1 c⁻¹) ^ 2 * max (max 1 c⁻¹) C * C) (e := 1) hε (by positivity)
    (by positivity) zero_le_one ?_
  intro y hy hy1 hy0
  have hB1 := hB' y hy hy1 hy0
  have hpd := hPD y hy hy1 hy0
  have hR1 : 1 ≤ logR a y := one_le_logR hy1 hy0
  have hLL : 1 ≤ Real.log (logR a y) := one_le_log_logR hy1 hy0
  have hK : 0 < C * logR a y := mul_pos hC (by linarith)
  refine ⟨contDiffAt_logdet (Γ := G) (hentry y hy hy0) hpd, ?_, ?_⟩
  · have hlo := logdet_mono (posDef_smul_one (r := r) hc) hpd.inv hB1.1
    have hhi := logdet_mono hpd.inv (posDef_smul_one (r := r) hK) hB1.2.1
    rw [logdet_smul_one hc, logdet_inv hpd] at hlo
    rw [logdet_smul_one hK, logdet_inv hpd, Real.log_mul hC.ne' (by linarith)] at hhi
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h1 : -|Real.log c| ≤ Real.log c := neg_abs_le _
    have h2 : Real.log C ≤ |Real.log C| := le_abs_self _
    have h3 : -((r : ℝ) * |Real.log c|) ≤ r * Real.log c := by
      have := mul_le_mul_of_nonneg_left h1 hr
      rwa [mul_neg] at this
    have p1 : 0 ≤ (r : ℝ) * |Real.log C| := mul_nonneg hr (abs_nonneg _)
    have p2 : 0 ≤ (r : ℝ) * |Real.log c| := mul_nonneg hr (abs_nonneg _)
    have p3 : (r : ℝ) * (|Real.log c| + |Real.log C|) ≤
        r * (|Real.log c| + |Real.log C|) * Real.log (logR a y) := by
      have : 0 ≤ (r : ℝ) * (|Real.log c| + |Real.log C|) := by positivity
      nlinarith
    have h4 : (r : ℝ) * Real.log C ≤ r * |Real.log C| := mul_le_mul_of_nonneg_left h2 hr
    have h5 : (r : ℝ) * (|Real.log c| + |Real.log C| + 1) ≤
        r * (|Real.log c| + |Real.log C| + 1) * Real.log (logR a y) := by
      have : 0 ≤ (r : ℝ) * (|Real.log c| + |Real.log C| + 1) := by positivity
      nlinarith
    have h6 : (r : ℝ) * Real.log (logR a y) ≤ r * (|Real.log c| + |Real.log C| + 1) * Real.log (logR a y) := by
      have : 0 ≤ Real.log (logR a y) := by linarith
      have : (0 : ℝ) ≤ |Real.log c| + |Real.log C| := by positivity
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  · set P : ℝ := max 1 c⁻¹ with hP
    set Q : ℝ := max P C * Real.exp (logR a y / 2) with hQ
    have hP1 : 1 ≤ P := le_max_left _ _
    have hE : 1 ≤ Real.exp (logR a y / 2) := Real.one_le_exp (by linarith)
    have hPQ : P ≤ Q := by
      have : P ≤ max P C := le_max_left _ _
      have : 0 ≤ max P C := by linarith
      nlinarith
    have hd := GlobalTheory.T.gram_matrix_sub_scalar_posSemidef r r (Fin n → ℂ) G (fun _ => (1 : Matrix (Fin r) (Fin r) ℂ)) y
      (C * logR a y)⁻¹ P Q (inv_pos.2 hK) (by linarith) hPQ
      (fun p q => ((hentry y hy hy0 p q).differentiableAt (by simp)))
      (fun p q => differentiableAt_const _)
      (by
        filter_upwards [hgood y hy hy1 hy0] with z hz
        refine ⟨hPD z hz.1 hz.2.1 hz.2.2, ?_⟩
        have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) = ⇑(Pi.basisFun ℂ (Fin r)) := by
          ext i j
          simp [Matrix.one_apply, Pi.single_apply, eq_comm]
        rw [Matrix.transpose_one, h1]
        exact (Pi.basisFun ℂ (Fin r)).linearIndependent)
      (by
        rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        exact ge_of_inv_le hK hpd hB1.2.1)
      (fun p q => ⟨(norm_entry_le hpd.posSemidef (le_of_inv_ge hc hpd hB1.1) p q).trans (le_max_right _ _),
        (hB1.2.2 p q).trans (by
          have : C ≤ max P C := le_max_right _ _
          have : 0 ≤ Real.exp (logR a y / 2) := by positivity
          nlinarith)⟩)
      (fun p q => ⟨by
          rw [Matrix.one_apply]
          split_ifs <;> simp <;> linarith,
        by simp [fderiv_const_apply]; linarith⟩)
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hd
    refine hd.trans (le_of_eq ?_)
    rw [Real.rpow_one, hQ, div_inv_eq_mul]
    ring
end AnalyticReference.An.H
