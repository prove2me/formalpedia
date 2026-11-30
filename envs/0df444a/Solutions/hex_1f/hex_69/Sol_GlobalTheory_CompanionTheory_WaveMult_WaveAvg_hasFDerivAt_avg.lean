-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveAvg.hasFDerivAt_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:09:04.440659+00:00
-- url     : https://prove2.me/submissions/50e00215-7e89-4110-8fc4-2a10e9287f1d

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d3.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenInvertibleMatrices
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_fe.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_7e.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqOfWaveSpeed
import Definitions.hex_6f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
import Theorems.hex_8c.hex_85.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_bump_integrable
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveAvg
variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveAvg
theorem _root_.solution {S : Set P} (hS : IsOpen S) {F : P → W} (hF : ContDiffOn ℝ ∞ F S)
    {c : ℝ → P} (hc : Continuous c) (hinv : ∀ p ∈ S, ∀ s, p + c s ∈ S) {g : ℝ → ℝ} {T : ℝ}
    (hg : Continuous g) (hT : ∀ s, T < |s| → g s = 0) {p₀ : P} (hp₀ : p₀ ∈ S) :
    Integrable (fun s => g s • fderiv ℝ F (p₀ + c s)) ∧
      HasFDerivAt (fun p => ∫ s, g s • F (p + c s)) (∫ s, g s • fderiv ℝ F (p₀ + c s)) p₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hp₀)
  have hcq : Continuous (fun q : P × ℝ => q.1 + c q.2) :=
    continuous_fst.add (hc.comp continuous_snd)
  have hK : IsCompact ((fun q : P × ℝ => q.1 + c q.2) ''
      (Metric.closedBall p₀ r ×ˢ Set.Icc (-T) T)) :=
    ((isCompact_closedBall p₀ r).prod isCompact_Icc).image hcq
  have hKS : ((fun q : P × ℝ => q.1 + c q.2) ''
      (Metric.closedBall p₀ r ×ˢ Set.Icc (-T) T)) ⊆ S := by
    rintro _ ⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩
    exact hinv p (hball hp) s
  have hF'c : ContinuousOn (fderiv ℝ F) S := hF.continuousOn_fderiv_of_isOpen hS (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'c.mono hKS)
  have hl : ∀ p ∈ S, Continuous (fun s => F (p + c s)) := fun p hp =>
    hF.continuousOn.comp_continuous (continuous_const.add hc) (hinv p hp)
  have hl' : ∀ p ∈ S, Continuous (fun s => fderiv ℝ F (p + c s)) := fun p hp =>
    hF'c.comp_continuous (continuous_const.add hc) (hinv p hp)
  have hi := bump_integrable hg hT (hl' p₀ hp₀)
  refine ⟨hi, ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun p s => g s • F (p + c s)) (F' := fun p s => g s • fderiv ℝ F (p + c s))
    (bound := fun s => ‖g s‖ * C) (s := Metric.ball p₀ r) (Metric.ball_mem_nhds p₀ hr)
    ?_ ?_ hi.aestronglyMeasurable ?_ ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds p₀ hr] with p hp
    exact (hg.smul (hl p (hball (Metric.ball_subset_closedBall hp)))).aestronglyMeasurable
  · exact bump_integrable hg hT (hl p₀ hp₀)
  · refine .of_forall fun s p hp => ?_
    by_cases hs : T < |s|
    · simp [hT s hs]
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (hC _ ⟨(p, s), ⟨Metric.ball_subset_closedBall hp, abs_le.1 (not_lt.1 hs)⟩, rfl⟩)
        (norm_nonneg _)
  · refine (hg.norm.mul continuous_const).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) T) ?_
    intro s hs
    have hs' : T < |s| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
    simp [hT s hs']
  · refine .of_forall fun s p hp => ?_
    have hpS : p + c s ∈ S := hinv p (hball (Metric.ball_subset_closedBall hp)) s
    have hd : HasFDerivAt F (fderiv ℝ F (p + c s)) (p + c s) :=
      ((hF.contDiffAt (hS.mem_nhds hpS)).differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_comp_add_right (c s)).2 hd).const_smul (g s)
end GlobalTheory.CompanionTheory.WaveMult.WaveAvg
