-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.LocApprox.loc_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:25:22.764378+00:00
-- url     : https://prove2.me/submissions/35969583-c323-413b-a597-0449138e2744

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
import Definitions.hex_89.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorSandwichApprox
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_74.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherSide
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
import Theorems.hex_d7.hex_4b.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_neg_mem_ball
import Theorems.hex_48.hex_e0.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_add_mem_ball
import Theorems.hex_d7.hex_9a.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_isOpen_ball
import Theorems.hex_b5.hex_04.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_isCompact_ball
import Theorems.hex_c0.hex_3c.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_exists_k_unif
import Theorems.hex_f9.hex_c0.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_exists_centres
import Theorems.hex_cb.hex_69.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_pointwise
import Theorems.hex_ae.hex_59.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_sigmaFinite_lam
import Theorems.hex_69.hex_d4.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_mem_boxS
import Theorems.hex_b7.hex_93.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_boxInd_eq
import Theorems.hex_c3.hex_54.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_real_boxS
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_2c.Thm_GlobalTheory_CompanionTheory_Mass_MeanV_Sandwich_antitone_ballV
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_LocFv_isLocR_Fv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi GlobalTheory.CompanionTheory.Equi.LocApprox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Equi.LocApprox
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)), IsStdV v lam → ∀ (ι : Type) [Fintype ι] (ψ : (ι → Fv F v) → ℝ), Continuous ψ → HasCompactSupport ψ → ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ → ∃ (k : ℕ) (C : Finset (ι → Fv F v)), (∀ y, |ψ y - ∑ c ∈ C, ψ c * boxInd v k c y| ≤ δ * ∑ c ∈ C, boxInd v k c y) ∧ (C.card : ℝ) * (((Ideal.absNorm v.asIdeal : ℝ) ^ k) ^ Fintype.card ι)⁻¹ ≤ B ∧ |(∫ y, ψ y ∂(Measure.pi fun _ => lam)) - ∑ c ∈ C, ψ c * (((Ideal.absNorm v.asIdeal : ℝ) ^ k) ^ Fintype.card ι)⁻¹| ≤ δ * B := by
  intro F _ _ v lam hstd ι _ ψ hψ hc
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  haveI := hstd.1
  obtain ⟨-, h1, h2, -⟩ := GlobalTheory.CompanionTheory.SW.LocFv.isLocR_Fv F v
  haveI := sigmaFinite_lam hstd
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ι → Fv F v), μ = Measure.pi fun _ => lam := ⟨_, rfl⟩
  haveI : μ.IsAddHaarMeasure := hμ ▸ inferInstance
  rw [← hμ]
  have hreal : ∀ k c, μ.real (boxS v k c) =
      (((Ideal.absNorm v.asIdeal : ℝ) ^ k) ^ Fintype.card ι)⁻¹ := fun k c => by
    rw [hμ]; exact real_boxS hstd k c
  have hmeas : ∀ k (c : ι → Fv F v), MeasurableSet (boxS v k c) := fun k c =>
    MeasurableSet.univ_pi fun i =>
      ((isOpen_ball v k).preimage (continuous_id.sub continuous_const)).measurableSet
  obtain ⟨W, hW⟩ : ∃ W : Set (ι → Fv F v), W =
      (fun p : (ι → Fv F v) × (ι → Fv F v) => p.1 + p.2) '' (tsupport ψ ×ˢ box0 v ι 0) := ⟨_, rfl⟩
  have hWc : IsCompact W := by
    rw [hW]
    exact (hc.prod (isCompact_univ_pi fun _ => isCompact_ball v 0)).image
      (continuous_fst.add continuous_snd)
  have hWfin : μ W ≠ ⊤ := hWc.measure_lt_top.ne
  refine ⟨μ.real W, measureReal_nonneg, fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := exists_k_unif v ι ψ hψ hc hδ
  obtain ⟨C, hCK, hdisj, hcov⟩ := exists_centres v ι k hc
  obtain ⟨vol, hvol⟩ : ∃ vol : ℝ, vol = (((Ideal.absNorm v.asIdeal : ℝ) ^ k) ^ Fintype.card ι)⁻¹ :=
    ⟨_, rfl⟩
  have hr : ∀ c, μ.real (boxS v k c) = vol := fun c => by rw [hvol]; exact hreal k c
  have hfin : ∀ c, μ (boxS v k c) ≠ ⊤ := by
    intro c
    have hcomp : IsCompact (boxS v k c) := by
      refine isCompact_univ_pi fun i => ?_
      have : (fun z : Fv F v => z - c i) ⁻¹' ballV v k = (fun z => z + c i) '' ballV v k := by
        ext z
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun h => ⟨z - c i, h, by simp⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
      rw [this]
      exact (isCompact_ball v k).image (continuous_id.add continuous_const)
    exact hcomp.measure_lt_top.ne
  have hsub : ∀ c ∈ C, boxS v k c ⊆ W := by
    intro c hc' y hy
    rw [hW]
    refine ⟨(c, y - c), ⟨hCK c hc', fun i _ => ?_⟩, by simp⟩
    exact GlobalTheory.CompanionTheory.Mass.MeanV.Sandwich.antitone_ballV v (Nat.zero_le k)
      ((mem_boxS v k c y).1 hy i)
  have hpd : (C : Set (ι → Fv F v)).PairwiseDisjoint (boxS v k) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun y hya hyb => hab (hdisj a ha b hb fun i => ?_)
    have h3 := add_mem_ball v k ((mem_boxS v k b y).1 hyb i)
      (neg_mem_ball v k ((mem_boxS v k a y).1 hya i))
    simpa using h3
  have hcard : (C.card : ℝ) * vol ≤ μ.real W := by
    calc (C.card : ℝ) * vol = ∑ c ∈ C, μ.real (boxS v k c) := by
          simp [hr]
      _ = μ.real (⋃ c ∈ C, boxS v k c) :=
          (measureReal_biUnion_finset hpd (fun c _ => hmeas k c) (fun c _ => hfin c)).symm
      _ ≤ μ.real W := measureReal_mono (Set.iUnion₂_subset hsub) hWfin
  have hcov' : ∀ y, ψ y ≠ 0 → ∃ c ∈ C, ∀ i, y i - c i ∈ ballV v k :=
    fun y hy => hcov y (subset_tsupport ψ hy)
  have hpt := pointwise v ι k ψ hδ C hk hdisj hcov'
  refine ⟨k, C, hpt, ?_, ?_⟩
  · rw [← hvol]; exact hcard
  rw [← hvol]
  have hψi : Integrable ψ μ := hψ.integrable_of_hasCompactSupport hc
  have hbi : ∀ c, Integrable (boxInd v k c) μ := by
    intro c
    rw [boxInd_eq]
    exact (integrable_indicator_iff (hmeas k c)).2
      (integrableOn_const (hfin c))
  have hint : ∀ c, ∫ y, boxInd v k c y ∂μ = vol := by
    intro c
    rw [boxInd_eq, integral_indicator_one (hmeas k c), hr]
  have hg : Integrable (fun y => ∑ c ∈ C, ψ c * boxInd v k c y) μ :=
    integrable_finset_sum _ fun c _ => (hbi c).const_mul _
  have hs : Integrable (fun y => ∑ c ∈ C, boxInd v k c y) μ :=
    integrable_finset_sum _ fun c _ => hbi c
  have e1 : ∫ y, ∑ c ∈ C, ψ c * boxInd v k c y ∂μ = ∑ c ∈ C, ψ c * vol := by
    rw [integral_finset_sum _ fun c _ => (hbi c).const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, hint]
  have e2 : ∫ y, ∑ c ∈ C, boxInd v k c y ∂μ = (C.card : ℝ) * vol := by
    rw [integral_finset_sum _ fun c _ => hbi c]
    simp [hint]
  have hb := norm_integral_le_of_norm_le (hs.const_mul δ)
    (Eventually.of_forall fun y => (by simpa [Real.norm_eq_abs] using hpt y :
      ‖ψ y - ∑ c ∈ C, ψ c * boxInd v k c y‖ ≤ δ * ∑ c ∈ C, boxInd v k c y))
  rw [integral_sub hψi hg, e1, integral_const_mul, e2, Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hcard hδ.le)
end GlobalTheory.CompanionTheory.Equi.LocApprox
