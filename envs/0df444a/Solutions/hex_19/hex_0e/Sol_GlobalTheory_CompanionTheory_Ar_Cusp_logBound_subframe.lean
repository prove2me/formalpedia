-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.logBound_subframe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:13:36.371227+00:00
-- url     : https://prove2.me/submissions/bcb9d45f-1ec0-4c1d-b6d6-12cbe870e20b

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_fa.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivialization
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PAnalyticDerivBound
import Definitions.hex_00.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramEntryDeriv
import Definitions.hex_f5.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryBound
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
import Theorems.hex_55.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_radius_eq
import Theorems.hex_33.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_smul_one_le
import Theorems.hex_c6.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_eventually_bounds
import Theorems.hex_70.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_inv_bounds
import Theorems.hex_3b.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_entry
import Theorems.hex_74.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_inv_diffOn
import Theorems.hex_82.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_periodPolydisc_frame
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiableOn
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_e4.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticDerivBound_proof_c4dc9482a97a
import Theorems.hex_3f.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_ChartBounds_proof_40793fde9b4d
import Theorems.hex_aa.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_GramEntryDeriv_proof_6d21669f8b15
import Theorems.hex_6c.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_InvEntryBound_proof_a14a7dfcd888
import Theorems.hex_06.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_InvEntryDeriv_proof_53682d2e3ca1
import Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LogDetGramDeriv_proof_744363b5faa9
import Theorems.hex_9e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_MatrixDetDeriv_proof_956b2a556dd4
import Theorems.hex_5f.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_cond_316c4d34b69f
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_45.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_cond_bac5aea4635c
import Theorems.hex_ce.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_proof_cb37c5d74969
import Theorems.hex_90.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_proof_f4ff773d4377
import Theorems.hex_c1.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuadMonomial_proof_22b86a7bc476
import Theorems.hex_ef.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuad_logLift_mem_420aa9a2a999
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_51.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_cond_486996f34029
import Theorems.hex_7a.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_expCover_logLift_06dd0ae602f8
import Theorems.hex_97.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_isOpen_punctured_dcac2e073bda
import Theorems.hex_71.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_logLift_mem_9850b514c279
import Theorems.hex_a3.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_one_le_chartRadius_c076bf66d5d4
import Theorems.hex_33.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_proof_27abaefb27c3
import Theorems.hex_22.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_cond_ec84fd83f2cc
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_proof_397d8edaeedc
import Theorems.hex_6a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_proof_687b7bbd009c
import Theorems.hex_3d.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogCoverDescent_proof_127abfd0e166
import Theorems.hex_5b.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_cond_f9f2c3ab48b3
import Theorems.hex_e7.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_proof_3bd5ae614b76
import Theorems.hex_ae.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_proof_5068d8d26e40
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_proof_a78a3cff7a91
import Theorems.hex_e3.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Regular_PuncturedExpOrder_proof_da882b5a154f
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_12.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_cond_95b17f3446db
import Theorems.hex_19.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_proof_f5a6b6c21e9e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (n a g m : ℕ) (Λ : Type) [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) (u : Fin m → (Fin n → ℂ) → Fin g → ℂ) (Γ : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ), (∀ i, DifferentiableOn ℂ (u i) (Metric.ball 0 1)) → LinearIndependent ℂ (fun i => u i 0) → (∀ z i j, Γ z i j = Real.pi * (u j z ⬝ᵥ L.H z *ᵥ star (u i z))) → ∃ ρ c C : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < C ∧ ∀ z ∈ Flat.punct n a ρ, ((Γ z)⁻¹ - (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef ∧ (((C * (Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖z i‖ ^ 2) else 0) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - (Γ z)⁻¹).PosSemidef ∧ ∀ p q, ‖fderiv ℝ (fun t => Γ t p q) z‖ ≤ C * Real.exp ((Real.exp 1 + ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖z i‖ ^ 2) else 0) / 2) := by
  intro n a g m Λ _ L u Γ hu hli hΓ
  obtain ⟨Q, A, hAd, hA0, hAH⟩ := GlobalTheory.CompanionTheory.Ar.Flat.exists_periodPolydisc_frame n a g Λ L
  obtain ⟨ρ₁, c, C₁, hρ₁, hρ₁1, hc, hb⟩ :=
    (ImTauBounds.cond RiemannExtensionSlices.proof PuncturedExpOrder.proof LogCoverDescent.proof) n a g Q
  obtain ⟨ρh, hρh, hρh1, ⟨Ch, hCh⟩, -⟩ :=
    (HodgeDerivative.cond RiemannExtensionSlices.proof PuncturedExpOrder.proof LogCoverDescent.proof) n a g Q
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  have hAc : ContinuousAt A 0 := by
    have : ContinuousOn A (Metric.ball 0 1) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hAd i j).continuousOn
    exact this.continuousAt (Metric.isOpen_ball.mem_nhds h0)
  have hdet : ContinuousAt (fun z => (A z).det) 0 :=
    (continuous_id.matrix_det).continuousAt.comp hAc
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hdet.eventually_ne hA0).and (Metric.ball_mem_nhds (0 : Fin n → ℂ) one_pos))
  obtain ⟨S, hSdef⟩ : ∃ S, S = Metric.ball (0 : Fin n → ℂ) ρ₂ := ⟨_, rfl⟩
  have hSo : IsOpen S := hSdef ▸ Metric.isOpen_ball
  have hS0 : (0 : Fin n → ℂ) ∈ S := hSdef ▸ Metric.mem_ball_self hρ₂
  have hS1 : S ⊆ Metric.ball 0 1 := fun z hz => (hball z (hSdef ▸ hz)).2
  have hSd : ∀ z ∈ S, (A z).det ≠ 0 := fun z hz => (hball z (hSdef ▸ hz)).1
  let F : (Fin n → ℂ) → Matrix (Fin g) (Fin m) ℂ := fun y => (Matrix.of (fun i => u i y) * (A y)⁻¹)ᵀ
  have hinvd := logBound_inv_diffOn A (fun i j => (hAd i j).mono hS1) hSd
  have hFd : ∀ j l, DifferentiableOn ℂ (fun y => F y j l) S := by
    intro j l
    simp only [F, Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply]
    refine DifferentiableOn.fun_sum fun k _ => ?_
    exact ((differentiableOn_pi.1 (hu l) k).mono hS1).mul (hinvd k j)
  have hFa : ∀ j l, AnalyticOnNhd ℂ (fun y => F y j l) S := fun j l =>
    GlobalTheory.SCV.analyticOnNhd_of_differentiableOn hSo (hFd j l)
  have hKS : Metric.closedBall (0 : Fin n → ℂ) (ρ₂ / 2) ⊆ S :=
    hSdef ▸ Metric.closedBall_subset_ball (by linarith)
  choose Ab hAb0 hAb using fun j l => AnalyticDerivBound.proof (fun y => F y j l) S _ hSo (hFa j l)
    (isCompact_closedBall (0 : Fin n → ℂ) (ρ₂ / 2)) hKS
  obtain ⟨bF, hbF⟩ : ∃ bF, bF = ∑ j, ∑ l, Ab j l + 1 := ⟨_, rfl⟩
  have hbF0 : 0 < bF := by
    have : 0 ≤ ∑ j, ∑ l, Ab j l := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => (hAb0 j l).le
    linarith
  have hAbF : ∀ j l, Ab j l ≤ bF := fun j l => by
    have s1 := Finset.single_le_sum (f := fun l => Ab j l) (fun l _ => (hAb0 j l).le) (Finset.mem_univ l)
    have s2 := Finset.single_le_sum (f := fun j => ∑ l, Ab j l)
      (fun j _ => Finset.sum_nonneg fun l _ => (hAb0 j l).le) (Finset.mem_univ j)
    linarith

  have hFc : ContinuousAt F 0 := by
    have : ContinuousOn F S :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hFd i j).continuousOn
    exact this.continuousAt (hSo.mem_nhds hS0)
  have hc2 : Continuous (fun M : Matrix (Fin g) (Fin m) ℂ => Mᴴ * M) :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_id
  have hTc : ContinuousAt (fun y => (F y)ᴴ * F y) 0 := hc2.continuousAt.comp hFc
  have hinj : Function.Injective (F 0).mulVec := by
    have h1 : Function.Injective fun v : Fin m → ℂ => v ᵥ* Matrix.of (fun i => u i 0) :=
      Matrix.vecMul_injective_iff.2 hli
    have hu0 : IsUnit (A 0)⁻¹ :=
      (Matrix.isUnit_nonsing_inv_iff).2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA0))
    have h2 := Matrix.vecMul_injective_of_isUnit hu0
    intro x y hxy
    simp only [F, Matrix.mulVec_transpose, ← Matrix.vecMul_vecMul] at hxy
    exact h1 (h2 hxy)
  obtain ⟨δ, K, hδ, hK, hev⟩ := logBound_eventually_bounds (fun y => (F y)ᴴ * F y) 0 hTc
    (Matrix.PosDef.conjTranspose_mul_self (F 0) hinj)
    (Eventually.of_forall fun y => Matrix.posSemidef_conjTranspose_mul_self _)
  obtain ⟨ρ₃, hρ₃, hb3⟩ := Metric.eventually_nhds_iff_ball.1 hev

  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min (min ρ₁ ρh) (min (ρ₂ / 2) ρ₃) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρdef ▸ lt_min (lt_min hρ₁ hρh) (lt_min (by linarith) hρ₃)
  have hρρ₁ : ρ ≤ ρ₁ := hρdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρρh : ρ ≤ ρh := hρdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρρ₂ : ρ ≤ ρ₂ / 2 := hρdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρρ₃ : ρ ≤ ρ₃ := hρdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hpi := Real.pi_pos
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = max C₁ 1 := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := hC₂ ▸ lt_max_of_lt_right one_pos
  obtain ⟨Ca, hCa⟩ : ∃ Ca, Ca = C₂ / (Real.pi * δ) := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = Real.pi * ((g : ℝ) ^ 2 * (2 * bF ^ 2 * c⁻¹ + bF ^ 2 * |Ch|)) := ⟨_, rfl⟩
  have hCa0 : 0 < Ca := hCa ▸ by positivity
  have hCb0 : 0 ≤ Cb := hCb ▸ by positivity
  refine ⟨ρ, (Real.pi * (c⁻¹ * K))⁻¹, Ca + Cb + 1, hρ0, by positivity, by positivity, fun z hz => ?_⟩
  obtain ⟨hzb, hz0⟩ := hz
  have hzn : ‖z‖ < ρ := by simpa [dist_zero_right] using hzb
  have hzS : z ∈ S := hSdef ▸ (mem_ball_zero_iff.2 (by linarith))
  have hz1 : z ∈ Metric.ball (0 : Fin n → ℂ) 1 := hS1 hzS
  have hcusp : ∀ j : Fin a, cuspCoord L.a_le z j ≠ 0 := fun j => hz0 _ (by simp)
  have hzp : z ∈ puncturedChart L.a_le (Metric.ball (0 : Fin n → ℂ) 1) := ⟨hz1, hcusp⟩
  have hw := HodgeDerivative.logLift_mem L.a_le hzp
  have hexp := HodgeDerivative.expCover_logLift L.a_le hcusp
  have hid : ∀ y, y ∈ puncturedChart L.a_le (Metric.ball (0 : Fin n → ℂ) 1) → y ∈ S →
      Γ y = Real.pi • ((F y)ᴴ * ((Q.hodge y).map Complex.ofReal)ᵀ * F y) := by
    intro y hy hyS
    have hwy := HodgeDerivative.logLift_mem L.a_le hy
    have hey := HodgeDerivative.expCover_logLift L.a_le hy.2
    have hAy := hAH _ hwy
    rw [hey] at hAy
    ext p q
    rw [hΓ, Matrix.smul_apply, Complex.real_smul]
    congr 1
    exact logBound_entry (fun i => u i y) (L.H y) (A y) _ (hSd y hyS) hAy p q
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (Q.τ (logLift a z)).map Complex.im := ⟨_, rfl⟩
  obtain ⟨hlow, hup⟩ := hb _ hw (by
    rw [hexp]
    exact Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hzn.le.trans hρρ₁))
  rw [hexp, ← hY] at hup
  rw [← hY] at hlow
  have hr1 := HodgeDerivative.one_le_chartRadius L.a_le hzp
  obtain ⟨r, hr⟩ : ∃ r, r = chartRadius L.a_le z := ⟨_, rfl⟩
  rw [← hr] at hup hr1
  have hr0 : 0 < r := by linarith
  have hup' : ((C₂ * r) • (1 : Matrix (Fin g) (Fin g) ℝ) - Y).PosSemidef := by
    have e : (C₂ * r) • (1 : Matrix (Fin g) (Fin g) ℝ) - Y =
        ((C₁ * r) • (1 : Matrix (Fin g) (Fin g) ℝ) - Y) +
          ((C₂ - C₁) * r) • (1 : Matrix (Fin g) (Fin g) ℝ) := by
      rw [sub_mul, sub_smul]
      abel
    rw [e]
    exact hup.add (Matrix.PosSemidef.one.smul
      (mul_nonneg (sub_nonneg.mpr (hC₂ ▸ le_max_left _ _)) hr0.le))
  obtain ⟨hδz, hKz⟩ := hb3 z (mem_ball_zero_iff.2 (by linarith))
  obtain ⟨i1, i2⟩ := logBound_inv_bounds Y (F z) hc (mul_pos hC₂0 hr0) hδ hK hlow hup' hδz hKz
  have hΓz : Γ z = Real.pi • ((F z)ᴴ * ((Y⁻¹).map Complex.ofReal)ᵀ * F z) := by
    rw [hY]
    exact hid z hzp hzS
  rw [← hΓz] at i1 i2
  have hcast : ∀ t : ℝ, (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
      t • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    intro t
    ext i j
    simp [Matrix.smul_apply]
  rw [← logBound_radius_eq L.a_le z, ← hr]
  refine ⟨?_, ?_, fun p q => ?_⟩
  · rw [hcast]
    exact Matrix.le_iff.1 i1
  · rw [hcast]
    refine Matrix.le_iff.1 (i2.trans (logBound_smul_one_le ?_))
    have e : (Real.pi * ((C₂ * r)⁻¹ * δ))⁻¹ = Ca * r := by
      rw [hCa]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hr0.le
  · obtain ⟨Z, hZ⟩ : ∃ Z : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℝ, Z = fun y => (Q.hodge y)ᵀ :=
      ⟨_, rfl⟩
    have hEq : (fun t => Γ t p q) =ᶠ[𝓝 z]
        fun t => Real.pi • ((F t)ᴴ * (Z t).map (fun x : ℝ => (x : ℂ)) * F t) p q := by
      have hU : puncturedChart L.a_le (Metric.ball (0 : Fin n → ℂ) 1) ∩ S ∈ 𝓝 z :=
        ((HodgeDerivative.isOpen_punctured L.a_le).inter hSo).mem_nhds ⟨hzp, hzS⟩
      filter_upwards [hU] with y hy
      rw [hid y hy.1 hy.2, Matrix.smul_apply, hZ]
      rfl
    have hE1 : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by positivity)
    have hzK : z ∈ Metric.closedBall (0 : Fin n → ℂ) (ρ₂ / 2) :=
      mem_closedBall_zero_iff.2 (by linarith)
    have hZf : ∀ j l, DifferentiableAt ℝ (fun y => Z y j l) z ∧ |Z z j l| ≤ c⁻¹ ∧
        ‖fderiv ℝ (fun y => Z y j l) z‖ ≤ |Ch| * Real.exp (r / 2) := by
      intro j l
      obtain ⟨d1, -, d3⟩ := hCh z (mem_closedBall_zero_iff.2 (by linarith)) hzp l j
      subst hZ
      refine ⟨d1, ?_, d3.trans ?_⟩
      · have := InvEntryBound.proof g Y c hc hlow l j
        rw [hY] at this
        exact this
      · rw [← hr]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hFf : ∀ j l, DifferentiableAt ℝ (fun y => F y j l) z ∧ ‖F z j l‖ ≤ bF ∧
        ‖fderiv ℝ (fun y => F y j l) z‖ ≤ bF := fun j l => by
      obtain ⟨d1, d2, d3⟩ := hAb j l z hzK
      exact ⟨d1, d2.trans (hAbF j l), d3.trans (hAbF j l)⟩
    obtain ⟨d1, -, d3⟩ := GramEntryDeriv.proof g m F Z z bF c⁻¹ (|Ch| * Real.exp (r / 2)) hFf hZf p q
    rw [hEq.fderiv_eq, fderiv_fun_const_smul d1, norm_smul, Real.norm_eq_abs, abs_of_pos hpi]
    have hci : 0 < c⁻¹ := inv_pos.2 hc
    have s1 : 2 * bF ^ 2 * c⁻¹ ≤ 2 * bF ^ 2 * c⁻¹ * Real.exp (r / 2) :=
      le_mul_of_one_le_right (by positivity) hE1
    calc Real.pi * ‖fderiv ℝ (fun q_1 => ((F q_1)ᴴ * (Z q_1).map (fun x : ℝ => (x : ℂ)) * F q_1) p q) z‖
        ≤ Real.pi * ((g : ℝ) ^ 2 * (2 * bF ^ 2 * c⁻¹ + bF ^ 2 * (|Ch| * Real.exp (r / 2)))) := by
          gcongr
      _ ≤ Real.pi * ((g : ℝ) ^ 2 * (2 * bF ^ 2 * c⁻¹ * Real.exp (r / 2) +
            bF ^ 2 * (|Ch| * Real.exp (r / 2)))) := by
          gcongr
      _ = Cb * Real.exp (r / 2) := by
          rw [hCb]
          ring
      _ ≤ (Ca + Cb + 1) * Real.exp (r / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
end GlobalTheory.CompanionTheory.Ar.Cusp
