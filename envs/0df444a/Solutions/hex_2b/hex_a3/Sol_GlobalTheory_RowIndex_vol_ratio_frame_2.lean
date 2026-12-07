-- Prove2me | solution 2 for GlobalTheory.RowIndex.vol_ratio_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:29:53.981486+00:00
-- url     : https://prove2.me/submissions/1b954854-e418-4156-bdd9-139e3e39a9ad

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_31.hex_1e.Thm_GlobalTheory_RowIndex_exists_dual_families
import Theorems.hex_fa.hex_4c.Thm_GlobalTheory_RowIndex_inMod_iff
import Theorems.hex_e8.hex_a8.Thm_GlobalTheory_RowIndex_sigI_mem
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_RowIndex_hI_neg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_31.hex_42.Thm_GlobalTheory_RightRegFund_map_one
import Theorems.hex_49.hex_c1.Thm_GlobalTheory_RowIndex_hI_smul
import Theorems.hex_01.hex_92.Thm_GlobalTheory_RowIndex_sigI_hI
import Theorems.hex_39.hex_f2.Thm_GlobalTheory_RowIndex_vol_ratio_rows
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_ce.hex_c3.Thm_GlobalTheory_RowLev_extId_eq_map_psi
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
variable {I : AutInst}
set_option maxHeartbeats 800000
namespace GlobalTheory.RowIndex
theorem _root_.solution {N f k s : ℕ} (hN : N = s + k + 1 + s) (hn : I.n = N) (g : Fin 2 → ℕ)
    (hg : ∀ i, (g i).Prime) (hne : g 0 ≠ g 1) (hrad : ∀ i, (Ideal.span {((g i : ℕ) : 𝓞 I.E)}).IsRadical)
    (hsp : ∀ i (v : HeightOneSpectrum (𝓞 I.E)), ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = g i)
    (hf : 0 < f) (hcard : ∀ i, {v : HeightOneSpectrum (𝓞 I.E) | ((g i : ℕ) : 𝓞 I.E) ∈ v.asIdeal}.ncard = 2 * f)
    (G : ℕ) (hG : G = g 0 * g 1) (𝔤 : Ideal (IntAf I.F I.E)) (h𝔤 : 𝔤 = Ideal.span {(G : IntAf I.F I.E)})
    (ε : IntAf I.F I.E) (e1 : ε * ε = ε) (e2 : ε * sigI I ε = 0) (e f' : Fin s → I.Lf) (z : I.Lf) (β β' : Fin k → I.Lf)
    (e3 : ∃ y : I.Lf, (1 - ε - sigI I ε) • z = (G : IntAf I.F I.E) • y)
    (g1 : ∀ a c, hI (e a) (e c) ∈ 𝔤 ∧ hI (f' a) (f' c) ∈ 𝔤 ∧ (hI (e a) (f' c) - if a = c then 1 else 0) ∈ 𝔤)
    (g2 : hI z z + 1 ∈ 𝔤) (g3 : ∀ a, hI (e a) z ∈ 𝔤 ∧ hI (f' a) z ∈ 𝔤)
    (g4 : ∀ i, hI z (β i) ∈ 𝔤 ∧ hI z (β' i) ∈ 𝔤 ∧
      ∀ a, hI (e a) (β i) ∈ 𝔤 ∧ hI (f' a) (β i) ∈ 𝔤 ∧ hI (e a) (β' i) ∈ 𝔤 ∧ hI (f' a) (β' i) ∈ 𝔤)
    (g5 : ∀ i j, (hI (β' i) (β j) - if i = j then ε else 0) ∈ 𝔤) (hβ : ∀ i, ε • β i = β i)
    (μf : Measure I.Gf) [μf.IsHaarMeasure] :
    (μf I.Kset).toReal / (μf (K2set I G (fun a => (e a).1) z.1 fun i => (β i).1)).toReal =
      Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 0)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f *
        Formalism.MainNotions.StandardLattice.idxLoc (ZMod (g 1)) N (Formalism.MainNotions.StandardLattice.IsRowLev k s) ^ f := by
  obtain ⟨b, b', b1, b2, b3, b4, b5, b6⟩ := exists_dual_families hN (hI (I := I)) e f' β β' z (-z)
  have hle : ∀ l (v : HeightOneSpectrum (𝓞 I.E)), ((g l : ℕ) : 𝓞 I.E) ∈ v.asIdeal → 𝔤 ≤ extId I v.asIdeal := by
    intro l v hv
    rw [h𝔤, Ideal.span_singleton_le_iff_mem, extId_eq_map_psi, ← map_natCast (psi I.F I.E) G]
    refine Ideal.mem_map_of_mem _ ?_
    rw [hG, Nat.cast_mul]
    fin_cases l
    · exact Ideal.mul_mem_right _ _ hv
    · exact Ideal.mul_mem_left _ _ hv
  have sw : ∀ {x y : I.Lf}, hI x y ∈ 𝔤 → hI y x ∈ 𝔤 := fun {x y} h => by
    rw [← sigI_hI, h𝔤]
    exact sigI_mem (h𝔤 ▸ h)
  have sw' : ∀ a c, (hI (f' a) (e c) - if a = c then 1 else 0) ∈ 𝔤 := fun a c => by
    have h := sigI_mem (h𝔤 ▸ (g1 c a).2.2)
    rw [map_sub, sigI_hI, apply_ite (sigI I), map_one, map_zero, if_congr eq_comm rfl rfl] at h
    exact h𝔤 ▸ h
  have e4 : 1 - ε - sigI I ε ∈ 𝔤 := by
    obtain ⟨y, hy⟩ := e3
    have h := congrArg (hI z) hy
    rw [hI_smul, hI_smul] at h
    have h' : 1 - ε - sigI I ε = (1 - ε - sigI I ε) * (hI z z + 1) - G * hI z y := by rw [← h]; ring
    rw [h']
    exact sub_mem (Ideal.mul_mem_left _ _ g2) (Ideal.mul_mem_right _ _ (h𝔤 ▸ Ideal.mem_span_singleton_self _))
  refine vol_ratio_rows hN hn g hg hne hrad hsp hf hcard ε e1 e2 (fun l v hv => hle l v hv e4) b b'
    (fun l v hv hε => ?_) b1 (fun j hj => by rw [(b2 j hj).1, (b2 j hj).2, neg_neg]) (fun j hj hj' => ?_) μf _
    fun x => ?_
  · have L := hle l v hv
    refine b6 (· ∈ extId I v.asIdeal) (fun a c => ⟨L (sw' a c), L (g1 a c).2.2, L (g1 a c).1, L (g1 a c).2.1⟩)
      (fun a c => ⟨L ((g4 c).2.2 a).2.1, L ((g4 c).2.2 a).1, L (sw ((g4 c).2.2 a).2.2.1),
        L (sw ((g4 c).2.2 a).2.2.2)⟩)
      (fun a => ⟨L (g3 a).2, L (g3 a).1, ?_, ?_⟩) (fun a c => ?_) (fun c => ⟨L (sw (g4 c).2.1), ?_⟩) ?_
    · rw [hI_neg]; exact neg_mem (L (sw (g3 a).1))
    · rw [hI_neg]; exact neg_mem (L (sw (g3 a).2))
    · have h := L (g5 a c)
      split_ifs at h ⊢
      · have := sub_mem h hε
        rwa [sub_sub, add_sub_cancel] at this
      · exact h
    · rw [hI_neg]; exact neg_mem (L (g4 c).1)
    · rw [hI_neg, ← neg_add']; exact neg_mem (L g2)
  · rw [(b4 j ⟨j.1 - s, by omega⟩ (by simp only; omega)).1, hβ]
  · subst hG
    show x ∈ I.Kset ∧ _ ↔ _
    rw [← exists_prop]
    refine exists_congr fun hx => ?_
    have hc : ∀ y : I.Lf, (latEnd hx y - y).1 = (I.fmat x - 1) *ᵥ y.1 := fun y => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
    simp only [hc, ← inMod_iff]
    have i1 : ∀ S, (fun a => (e a).1) '' S = Subtype.val '' (e '' S) := fun S => (Set.image_image _ _ _).symm
    have i2 : ∀ S, (fun a => (β a).1) '' S = Subtype.val '' (β '' S) := fun S => (Set.image_image _ _ _).symm
    have i3 : (Set.range fun a => (e a).1) = Subtype.val '' Set.range e := Set.range_comp Subtype.val e
    unfold K2cong
    simp only [i1, i2, i3, ← Set.image_union]
    constructor
    · rintro ⟨H1, H2, H3⟩
      refine ⟨fun j hj => ?_, fun j hj => by rw [b5, (b2 j hj).1]; exact H2⟩
      by_cases h : j.1 < s
      · rw [(b3 j ⟨_, h⟩ rfl).1, (b3 j ⟨_, h⟩ rfl).2]; exact H1 _
      · have h' : j.1 = s + (⟨j.1 - s, by omega⟩ : Fin k).1 := by simp only; omega
        rw [(b4 j _ h').1, (b4 j _ h').2]; exact H3 _
    · rintro ⟨H1, H2⟩
      refine ⟨fun a => ?_, ?_, fun a => ?_⟩
      · have ha := a.2
        have h := H1 ⟨a.1, by omega⟩ (by simp only; omega)
        rwa [(b3 _ a rfl).1, (b3 _ a rfl).2] at h
      · have h := H2 ⟨s + k, by omega⟩ rfl
        rwa [b5, (b2 _ rfl).1] at h
      · have ha := a.2
        have h := H1 ⟨s + a.1, by omega⟩ (by simp only; omega)
        rwa [(b4 _ a rfl).1, (b4 _ a rfl).2] at h
end GlobalTheory.RowIndex
