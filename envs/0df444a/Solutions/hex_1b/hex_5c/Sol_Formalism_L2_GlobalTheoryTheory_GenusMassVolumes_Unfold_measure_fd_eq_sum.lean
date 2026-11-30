-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measure_fd_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:34:25.609865+00:00
-- url     : https://prove2.me/submissions/cb9e9d22-aa95-41b6-9f87-4dfa9863997b

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Theorems.hex_7b.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableConstSMul_subgroup
import Theorems.hex_b9.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_smulInvariant_subgroup
import Theorems.hex_41.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_hit_empty
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
open Classical
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
theorem _root_.solution {Γ K : Subgroup G} [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hK : MeasurableSet (K : Set G)) {ι : Type*} [Fintype ι] (g : ι → G)
    (hcov : ∀ x : G, ∃ i, ∃ γ : Γ, ∃ k : K, x = (γ : G) * g i * k)
    (hdisj : ∀ i j (γ γ' : Γ) (k k' : K), (γ : G) * g i * k = (γ' : G) * g j * k' → i = j)
    (hfin : ∀ i, (stab Γ K (g i)).Finite)
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) :
    μ 𝓕 = ∑ i, μ K * ((Nat.card (stab Γ K (g i)) : ENNReal))⁻¹ := by
  have := measurableConstSMul_subgroup Γ
  have := smulInvariant_subgroup Γ μ

  let T : ι → Set G := fun i => (fun y => (g i)⁻¹ * y) ⁻¹' (K : Set G)
  have hT : ∀ i, MeasurableSet (T i) := fun i => (measurable_const_mul _) hK
  let f : G → ENNReal := fun y => ∑ i, ((Nat.card (stab Γ K (g i)) : ENNReal))⁻¹ * (T i).indicator 1 y
  have hf : Measurable f := Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator (hT i)).const_mul _

  have hG : ∫⁻ y, f y ∂μ = ∑ i, μ K * ((Nat.card (stab Γ K (g i)) : ENNReal))⁻¹ := by
    rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hT i)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hT i)), lintegral_indicator_one (hT i),
      measure_preimage_mul, mul_comm]

  have hpt : ∀ x, ∑' γ : Γ, f (γ • x) = 1 := by
    intro x
    obtain ⟨j, δ, k, rfl⟩ := hcov x
    have hsum : ∀ i, ∑' γ : Γ, (T i).indicator (1 : G → ENNReal) (γ • ((δ : G) * g j * k)) =
        Nat.card (hit Γ K (g i) ((δ : G) * g j * k)) := by
      intro i
      have hfin' : (hit Γ K (g i) ((δ : G) * g j * k)).Finite := by
        by_cases hij : i = j
        · rw [hij]
          have := (hfin j).to_subtype
          have : Finite (hit Γ K (g j) ((δ : G) * g j * k)) := Finite.of_equiv _ (hitEquiv (g j) δ k).symm
          exact Set.toFinite _
        · rw [hit_empty g hdisj δ k i hij]; exact Set.finite_empty
      have e : (fun γ : Γ => (T i).indicator (1 : G → ENNReal) (γ • ((δ : G) * g j * k))) =
          (hit Γ K (g i) ((δ : G) * g j * k)).indicator 1 := by
        funext γ
        simp only [Set.indicator, T, hit, Set.mem_preimage, Set.mem_ofPred_eq, Subgroup.smul_def,
          smul_eq_mul, SetLike.mem_coe, Pi.one_apply]
        by_cases h : (g i)⁻¹ * ((γ : G) * ((δ : G) * g j * k)) ∈ K <;> simp [h]
      rw [e, ← tsum_subtype]
      haveI := hfin'.fintype
      rw [tsum_fintype]
      simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_eq_nat_card]
    have hswap : ∑' γ : Γ, f (γ • ((δ : G) * g j * k)) =
        ∑ i, ((Nat.card (stab Γ K (g i)) : ENNReal))⁻¹ *
          ∑' γ : Γ, (T i).indicator (1 : G → ENNReal) (γ • ((δ : G) * g j * k)) := by
      simp only [f]
      rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.tsum_mul_left]
    rw [hswap, Finset.sum_eq_single j]
    · rw [hsum j, Nat.card_congr (hitEquiv (g j) δ k)]
      have hne : (Nat.card (stab Γ K (g j)) : ENNReal) ≠ 0 := by
        have := (hfin j).to_subtype
        have hne : Nonempty (stab Γ K (g j)) := ⟨⟨1, by simp [stab]⟩⟩
        exact_mod_cast (Nat.card_pos (α := stab Γ K (g j))).ne'
      exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)
    · intro i _ hij
      rw [hsum i, hit_empty g hdisj δ k i hij]
      simp
    · intro h; exact absurd (Finset.mem_univ j) h

  have hmeas : ∀ γ : Γ, Measurable fun x => f (γ • x) := fun γ => hf.comp (measurable_const_smul γ)
  calc μ 𝓕 = ∫⁻ x in 𝓕, 1 ∂μ := (setLIntegral_one 𝓕).symm
    _ = ∫⁻ x in 𝓕, ∑' γ : Γ, f (γ • x) ∂μ := by simp only [hpt]
    _ = ∑' γ : Γ, ∫⁻ x in 𝓕, f (γ • x) ∂μ := lintegral_tsum fun γ => (hmeas γ).aemeasurable
    _ = ∫⁻ y, f y ∂μ := (h𝓕.lintegral_eq_tsum'' f).symm
    _ = _ := hG
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
