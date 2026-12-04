-- Prove2me | solution 1 for GlobalTheory.RowIndex.exists_dual_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:59.211479+00:00
-- url     : https://prove2.me/submissions/5e94c18d-d315-428e-b14d-67ce0fb96f47

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_4f.hex_a4.Thm_GlobalTheory_RowIndex_exists_family
import Theorems.hex_f9.hex_4a.Thm_GlobalTheory_RowIndex_index_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open GlobalTheory.RowLev GlobalTheory.RowLev.Inhab IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RowIndex
namespace GlobalTheory.RowIndex
theorem _root_.solution {V R : Type} [CommRing R] {N k s : ℕ} (hN : N = s + k + 1 + s) (h : V → V → R)
    (e f : Fin s → V) (β β' : Fin k → V) (z z' : V) :
    ∃ b b' : Fin N → V, (∀ j : Fin N, j.1 < s → b j = b' j.rev) ∧ (∀ j : Fin N, j.1 = s + k → b j = z ∧ b' j = z') ∧
      (∀ (j : Fin N) (a : Fin s), j.1 = a.1 → b j = e a ∧ b '' {i | i < j} = e '' {c | c.1 < a.1}) ∧
      (∀ (j : Fin N) (a : Fin k), j.1 = s + a.1 →
        b j = β a ∧ b '' {i | i < j} = Set.range e ∪ β '' {c | c.1 < a.1}) ∧
      b '' {i | i.1 < s} = Set.range e ∧
      ∀ 𝔞 : R → Prop, (∀ a c, 𝔞 (h (f a) (e c) - if a = c then 1 else 0) ∧ 𝔞 (h (e a) (f c) - if a = c then 1 else 0) ∧
          𝔞 (h (e a) (e c)) ∧ 𝔞 (h (f a) (f c))) →
        (∀ a c, 𝔞 (h (f a) (β c)) ∧ 𝔞 (h (e a) (β c)) ∧ 𝔞 (h (β' c) (e a)) ∧ 𝔞 (h (β' c) (f a))) →
        (∀ a, 𝔞 (h (f a) z) ∧ 𝔞 (h (e a) z) ∧ 𝔞 (h z' (e a)) ∧ 𝔞 (h z' (f a))) →
        (∀ a c, 𝔞 (h (β' a) (β c) - if a = c then 1 else 0)) → (∀ c, 𝔞 (h (β' c) z) ∧ 𝔞 (h z' (β c))) →
        𝔞 (h z' z - 1) → ∀ i j, 𝔞 (h (b' i) (b j) - if i = j then 1 else 0) := by
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_family hN e β z f
  obtain ⟨b', c1, c2, c3, c4⟩ := exists_family hN f β' z' e
  have seg : ∀ (t : ℕ), t ≤ s → b '' {i | i.1 < t} = e '' {c | c.1 < t} := fun t ht => by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.1, lt_of_lt_of_le hi ht⟩, hi, (b1 _ _ rfl).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c.1, by have := c.2; omega⟩, hc, b1 _ _ rfl⟩
  have seg' : b '' {i | i.1 < s} = Set.range e := by
    rw [seg s le_rfl, ← Set.image_univ]
    exact congrArg _ (Set.eq_univ_of_forall fun c => c.2)
  refine ⟨b, b', fun j hj => ?_, fun j hj => ⟨b3 j hj, c3 j hj⟩, fun j a hj => ⟨b1 j a hj, ?_⟩,
    fun j a hj => ⟨b2 j a hj, ?_⟩, seg', fun 𝔞 g1 g2 g3 g4 g5 g6 i j => ?_⟩
  · rw [b1 j ⟨j.1, hj⟩ rfl, c4 j.rev ⟨j.1, hj⟩ (by rw [Fin.val_rev]; simp only; omega)]
  · rw [← seg a.1 a.2.le, ← hj]
    rfl
  · rw [← seg']
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i.1 < j.1 := hi
      have := a.2
      by_cases h : i.1 < s
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr ⟨⟨i.1 - s, by omega⟩, by show i.1 - s < a.1; omega, (b2 _ _ (by simp only; omega)).symm⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩)
      · have hi' : i.1 < s := hi
        exact ⟨i, by show i.1 < j.1; omega, rfl⟩
      · have hc' : c.1 < a.1 := hc
        have := j.2
        exact ⟨⟨s + c.1, by omega⟩, by show s + c.1 < j.1; omega, b2 _ _ rfl⟩
  · have off : i.1 ≠ j.1 → ∀ x : R, 𝔞 x → 𝔞 (x - if i = j then 1 else 0) := fun hne x hx => by
      rwa [if_neg (fun e => hne (congrArg Fin.val e)), sub_zero]
    have on : ∀ {t : ℕ} (a c : Fin t), (i.1 = j.1 ↔ a.1 = c.1) → ∀ x : R,
        𝔞 (x - if a = c then 1 else 0) → 𝔞 (x - if i = j then 1 else 0) := fun a c hh x hx => by
      rwa [if_congr (Fin.ext_iff.trans (hh.trans Fin.ext_iff.symm)) rfl rfl]
    rcases index_cases hN i with ⟨a, ha⟩ | ⟨a, ha⟩ | ha | ⟨a, ha⟩ <;>
      rcases index_cases hN j with ⟨c, hc⟩ | ⟨c, hc⟩ | hc | ⟨c, hc⟩
    · rw [c1 i a ha, b1 j c hc]; exact on a c (by omega) _ (g1 a c).1
    · rw [c1 i a ha, b2 j c hc]; exact off (by omega) _ (g2 a c).1
    · rw [c1 i a ha, b3 j hc]; exact off (by omega) _ (g3 a).1
    · rw [c1 i a ha, b4 j c hc]; exact off (by omega) _ (g1 a c).2.2.2
    · rw [c2 i a ha, b1 j c hc]; exact off (by omega) _ (g2 c a).2.2.1
    · rw [c2 i a ha, b2 j c hc]; exact on a c (by omega) _ (g4 a c)
    · rw [c2 i a ha, b3 j hc]; exact off (by omega) _ (g5 a).1
    · rw [c2 i a ha, b4 j c hc]; exact off (by omega) _ (g2 c a).2.2.2
    · rw [c3 i ha, b1 j c hc]; exact off (by omega) _ (g3 c).2.2.1
    · rw [c3 i ha, b2 j c hc]; exact off (by omega) _ (g5 c).2
    · rw [c3 i ha, b3 j hc, if_pos (Fin.ext (ha.trans hc.symm))]; exact g6
    · rw [c3 i ha, b4 j c hc]; exact off (by omega) _ (g3 c).2.2.2
    · rw [c4 i a ha, b1 j c hc]; exact off (by omega) _ (g1 a c).2.2.1
    · rw [c4 i a ha, b2 j c hc]; exact off (by omega) _ (g2 a c).2.1
    · rw [c4 i a ha, b3 j hc]; exact off (by omega) _ (g3 a).2.1
    · rw [c4 i a ha, b4 j c hc]; exact on a c (by omega) _ (g1 a c).2.1
end GlobalTheory.RowIndex
