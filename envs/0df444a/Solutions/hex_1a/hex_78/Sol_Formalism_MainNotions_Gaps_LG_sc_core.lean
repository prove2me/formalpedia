-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.sc_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:20.299704+00:00
-- url     : https://prove2.me/submissions/77f4063d-0b4c-466a-8093-bb4d647c3ecc

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_f4.hex_be.Thm_Formalism_MainNotions_Gaps_LG_sc_exists_emb
import Theorems.hex_d2.hex_2e.Thm_Formalism_MainNotions_Gaps_LG_sc_exists_iso
import Theorems.hex_c4.hex_d8.Thm_Formalism_MainNotions_Gaps_LG_sc_emb_int
import Theorems.hex_5d.hex_34.Thm_Formalism_MainNotions_Gaps_LG_sc_val_one
import Theorems.hex_81.hex_61.Thm_Formalism_MainNotions_Gaps_LG_sc_val_lt_one
import Theorems.hex_ea.hex_4a.Thm_Formalism_MainNotions_Gaps_LG_sc_left_mem
import Theorems.hex_63.hex_f8.Thm_Formalism_MainNotions_Gaps_LG_sc_right_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Polynomial
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x → ∃ a, algebraMap F E a = x) (h2 : Module.finrank F E = 2)
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 E) (t N : 𝓞 F)
    (ht : algebraMap F E (t : F) = (a : E) + σ a) (hN : algebraMap F E (N : F) = (a : E) * σ a)
    (hNv : N ∈ v.asIdeal) (htv : t ∉ v.asIdeal) : Nonempty (SplitCore σ v) := by
  let f : Polynomial (v.adicCompletionIntegers F) :=
    X ^ 2 - C (algebraMap (𝓞 F) (v.adicCompletionIntegers F) t) * X +
      C (algebraMap (𝓞 F) (v.adicCompletionIntegers F) N)
  have hf : f.Monic := by
    show (X ^ 2 - C _ * X + C _ : Polynomial (v.adicCompletionIntegers F)).Monic
    monicity!
  have h₁ : f.eval 0 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    have : f.eval 0 = algebraMap (𝓞 F) (v.adicCompletionIntegers F) N := by simp [f]
    rw [this, Examples₂.adicInt_mem_max_iff]
    exact sc_val_lt_one v N hNv
  have h₂ : IsUnit (f.derivative.eval 0) := by
    have : f.derivative.eval 0 = - algebraMap (𝓞 F) (v.adicCompletionIntegers F) t := by
      simp [f, derivative_pow]
    rw [this]
    exact (Examples₂.adicInt_isUnit_of_not_mem v t htv).neg
  obtain ⟨r, hr, -⟩ := HenselianLocalRing.is_henselian f hf 0 h₁ h₂
  have hr0 : r ^ 2 - algebraMap (𝓞 F) (v.adicCompletionIntegers F) t * r +
      algebraMap (𝓞 F) (v.adicCompletionIntegers F) N = 0 := by
    have := hr
    simpa [f, IsRoot.def] using this
  have hr' : (r : v.adicCompletion F) ^ 2 - algebraMap F (v.adicCompletion F) (t : F) * r +
      algebraMap F (v.adicCompletion F) (N : F) = 0 :=
    congrArg (fun z : v.adicCompletionIntegers F => (z : v.adicCompletion F)) hr0
  have hb : σ ((a : E) - σ a) = -((a : E) - σ a) := by rw [map_sub, hσ]; ring
  have hb2 : ((a : E) - σ a) ^ 2 = algebraMap F E ((t : F) ^ 2 - 4 * (N : F)) := by
    rw [map_sub, map_pow, map_mul, ht, hN, map_ofNat]; ring
  have hρ2 : (2 * (r : v.adicCompletion F) - algebraMap F (v.adicCompletion F) (t : F)) ^ 2 =
      algebraMap F (v.adicCompletion F) ((t : F) ^ 2 - 4 * (N : F)) := by
    rw [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination 4 * hr'
  have hDv : t ^ 2 - 4 * N ∉ v.asIdeal := fun h => by
    have : t ^ 2 ∈ v.asIdeal := by
      have := add_mem h (v.asIdeal.mul_mem_left 4 hNv)
      simpa using this
    exact htv (v.isPrime.mem_of_pow_mem 2 this)
  have hD : Valued.v (algebraMap F (v.adicCompletion F) ((t : F) ^ 2 - 4 * (N : F))) = 1 := by
    have e : (t : F) ^ 2 - 4 * (N : F) = algebraMap (𝓞 F) F (t ^ 2 - 4 * N) := by
      rw [map_sub, map_pow, map_mul, map_ofNat]
    rw [e]; exact sc_val_one v _ hDv
  have hρv : Valued.v (2 * (r : v.adicCompletion F) - algebraMap F (v.adicCompletion F) (t : F)) = 1 := by
    have : Valued.v (2 * (r : v.adicCompletion F) - algebraMap F (v.adicCompletion F) (t : F)) ^ 2 = 1 := by
      rw [← map_pow, hρ2, hD]
    exact (pow_eq_one_iff.1 this).resolve_right two_ne_zero
  have hb0 : (a : E) - σ a ≠ 0 := fun h => by
    rw [h] at hb2
    have h0 : ((t : F) ^ 2 - 4 * (N : F)) = 0 := by
      apply (algebraMap F E).injective
      rw [← hb2]; simp
    rw [h0] at hD
    simp at hD
  obtain ⟨ψ, hψb⟩ := sc_exists_emb σ hσ hfix _ hb0 hb _ hb2 _ hρ2
  obtain ⟨φ, hφ⟩ := sc_exists_iso σ h2 ψ _ hb0 hb
  set ρ := 2 * (r : v.adicCompletion F) - algebraMap F (v.adicCompletion F) (t : F) with hρ
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρv; simp at hρv
  refine ⟨⟨φ, fun x => ?_, fun c => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul x c =>
      have : sigR σ (v.adicCompletion F) (x ⊗ₜ[F] c) = σ x ⊗ₜ[F] c := rfl
      rw [this, hφ, hφ, hσ]; rfl
  · rw [hφ]; simp
  · have hle : intV E v ≤ ((v.adicCompletionIntegers F).toSubring.prod
        (v.adicCompletionIntegers F).toSubring).comap φ.toRingHom := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩ | ⟨⟨c, hc⟩, rfl⟩)
      · show φ ((algebraMap (𝓞 E) E y) ⊗ₜ[F] (1 : v.adicCompletion F)) ∈ Subring.prod _ _
        have hσy : ∃ y' : 𝓞 E, (y' : E) = σ (y : E) :=
          ⟨⟨σ (y : E), (RingOfIntegers.isIntegral_coe y).map σ⟩, rfl⟩
        obtain ⟨y', hy'⟩ := hσy
        rw [hφ]
        refine ⟨?_, ?_⟩
        · simpa using sc_emb_int v ψ y
        · show (1 : v.adicCompletion F) * ψ (σ (algebraMap (𝓞 E) E y)) ∈ _
          rw [one_mul]
          have := sc_emb_int v ψ y'
          rwa [hy'] at this
      · show φ ((1 : E) ⊗ₜ[F] c) ∈ Subring.prod _ _
        rw [hφ]
        refine ⟨?_, ?_⟩ <;> simpa using hc
    exact hle hx
  · obtain ⟨h1, h2'⟩ := hx
    have hσa : ∃ y' : 𝓞 E, (y' : E) = σ (a : E) :=
      ⟨⟨σ (a : E), (RingOfIntegers.isIntegral_coe a).map σ⟩, rfl⟩
    obtain ⟨a', ha'⟩ := hσa
    have hρi : ρ⁻¹ ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hρv, inv_one]
    have he1 : ((a : E) ⊗ₜ[F] (1 : v.adicCompletion F) - (1 : E) ⊗ₜ[F] ψ (σ a)) * ((1 : E) ⊗ₜ[F] ρ⁻¹) ∈ intV E v := by
      refine mul_mem (sub_mem (sc_left_mem v a) (sc_right_mem v _ ?_)) (sc_right_mem v _ hρi)
      rw [← ha']; exact sc_emb_int v ψ a'
    have hφe : φ (((a : E) ⊗ₜ[F] (1 : v.adicCompletion F) - (1 : E) ⊗ₜ[F] ψ (σ a)) * ((1 : E) ⊗ₜ[F] ρ⁻¹)) = (1, 0) := by
      rw [map_mul, map_sub, hφ, hφ, hφ]
      have hd : ψ (a : E) - ψ (σ a) = ρ := by rw [← map_sub, hψb]
      refine Prod.ext ?_ ?_
      · show (1 * ψ (a : E) - ψ (σ a) * ψ 1) * (ρ⁻¹ * ψ 1) = 1
        rw [map_one, one_mul, mul_one, mul_one, hd, mul_inv_cancel₀ hρ0]
      · show (1 * ψ (σ (a : E)) - ψ (σ a) * ψ (σ 1)) * (ρ⁻¹ * ψ (σ 1)) = 0
        rw [map_one, map_one]; ring
    obtain ⟨e₁, he1, hφe⟩ : ∃ e₁, e₁ ∈ intV E v ∧ φ e₁ = (1, 0) := ⟨_, he1, hφe⟩
    have hx : x = (1 : E) ⊗ₜ[F] (φ x).1 * e₁ + (1 : E) ⊗ₜ[F] (φ x).2 * (1 - e₁) := by
      apply φ.injective
      rw [map_add, map_mul, map_mul, map_sub, map_one, hφe, hφ, hφ]
      refine Prod.ext ?_ ?_
      · show (φ x).1 = (φ x).1 * ψ 1 * 1 + (φ x).2 * ψ 1 * (1 - 1)
        rw [map_one]; ring
      · show (φ x).2 = (φ x).1 * ψ (σ 1) * 0 + (φ x).2 * ψ (σ 1) * (1 - 0)
        rw [map_one, map_one]; ring
    rw [hx]
    exact add_mem (mul_mem (sc_right_mem v _ h1) he1)
      (mul_mem (sc_right_mem v _ h2') (sub_mem (one_mem _) he1))
end Formalism.MainNotions.Gaps.LG
