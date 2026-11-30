-- Prove2me | solution 1 for GlobalTheory.SumWCompare.existsUnique_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:46:09.893054+00:00
-- url     : https://prove2.me/submissions/4c97cf0d-bf70-4aeb-858d-9d34963b106b

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_44.hex_ab.Thm_GlobalTheory_SumWCompare_cj_coe
import Theorems.hex_38.hex_65.Thm_GlobalTheory_SumWCompare_coe_algMap
import Theorems.hex_95.hex_7f.Thm_GlobalTheory_SumWCompare_cj_algMap
import Theorems.hex_0f.hex_7b.Thm_GlobalTheory_SumWCompare_exists_norm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.SumWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.SumWCompare
theorem _root_.solution (hc : CMData F E) {g : ℕ} {p : 𝓞 E} (hn : (p : E) * star (p : E) = (g : E))
    (hs : ∀ w : Pl E, p ∈ w.asIdeal → ∀ c : 𝓞 E, (c : E) = star (p : E) → c ∉ w.asIdeal)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (g : 𝓞 F) ∈ v.asIdeal) :
    ∃! w : Pl E, p ∈ w.asIdeal ∧ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
  have hn' : p * cj E p = (g : 𝓞 E) := RingOfIntegers.ext (by simpa [cj_coe] using hn)
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 E)) := fun a b h =>
    RingOfIntegers.ext ((algebraMap F E).injective (by rw [← coe_algMap, ← coe_algMap, h]))
  have hle : ∀ w w' : Pl E, (p ∈ w.asIdeal ∧ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) →
      (p ∈ w'.asIdeal ∧ w'.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) → w.asIdeal ≤ w'.asIdeal := by
    intro w w' h h'
    have key : ∀ y ∈ w.asIdeal, y ∉ w'.asIdeal → cj E y ∈ w'.asIdeal := by
      intro y hy hy'
      obtain ⟨x, hx⟩ := exists_norm hc y
      have h1 : x ∈ v.asIdeal := by
        rw [← h.2, Ideal.mem_comap, hx]; exact w.asIdeal.mul_mem_right _ hy
      rw [← h'.2, Ideal.mem_comap, hx] at h1
      exact (w'.isPrime.mem_or_mem h1).resolve_left hy'
    intro y hy
    by_contra hy'
    have h1 := key y hy hy'
    have h2 := key (y + p) (w.asIdeal.add_mem hy h.1) (fun h3 => hy' (by simpa using w'.asIdeal.sub_mem h3 h'.1))
    rw [map_add] at h2
    exact hs w' h'.1 (cj E p) (cj_coe p) (by simpa using w'.asIdeal.sub_mem h2 h1)
  have hex : ∃ w : Pl E, p ∈ w.asIdeal ∧ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 E) v.asIdeal ⊥ (by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot, map_eq_zero_iff _ hinj] at hx
      rw [hx]; exact zero_mem _)
    have hne : ∀ Q : Ideal (𝓞 E), Q.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal → Q ≠ ⊥ := by
      rintro Q hQ rfl
      exact v.ne_bot (by rw [← hQ, Ideal.comap_bot_of_injective _ hinj])
    have hg : p * cj E p ∈ Q := by
      rw [← hQv, Ideal.mem_comap, map_natCast] at hv
      rwa [hn']
    rcases hQ.mem_or_mem hg with h | h
    · exact ⟨⟨Q, hQ, hne Q hQv⟩, h, hQv⟩
    · have hQ' : (Q.comap (cj E)).comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
        rw [← hQv]; ext x; simp only [Ideal.mem_comap, cj_algMap hc]
      exact ⟨⟨Q.comap (cj E), Ideal.comap_isPrime _ _, hne _ hQ'⟩, h, hQ'⟩
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, fun w' hw' => HeightOneSpectrum.ext (le_antisymm (hle _ _ hw' hw) (hle _ _ hw hw'))⟩
end GlobalTheory.SumWCompare
