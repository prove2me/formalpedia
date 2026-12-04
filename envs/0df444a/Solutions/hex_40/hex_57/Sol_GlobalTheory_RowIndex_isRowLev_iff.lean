-- Prove2me | solution 1 for GlobalTheory.RowIndex.isRowLev_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:49.63921+00:00
-- url     : https://prove2.me/submissions/8c49d161-20a0-4f65-94bb-c47ada38fe9e

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_35.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioProd
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_RowIndex_rows_unitri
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
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG MeasureTheory
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
namespace GlobalTheory.RowIndex
theorem _root_.solution {R : Type} [CommRing R] {N k s : ℕ} (A B : Matrix (Fin N) (Fin N) R) (h : B * A = 1)
    (h' : A * B = 1) :
    Formalism.MainNotions.StandardLattice.IsRowLev k s A ↔
      (∀ j : Fin N, j.1 < s + k → ∀ i, ¬ i < j → (A - 1) i j = 0) ∧
      (∀ j : Fin N, j.1 = s + k → ∀ i : Fin N, ¬ i.1 < s → (A - 1) i j = 0) ∧
      (∀ i : Fin N, s + k ≤ i.1 → ∀ j, ¬ i < j → (B - 1) i j = 0) := by
  have key : ∀ i : Fin N, Formalism.MainNotions.StandardLattice.blk s k i.1 = s ↔ (s ≤ i.1 ∧ i.1 ≤ s + k) := by
    intro i
    unfold Formalism.MainNotions.StandardLattice.blk
    split_ifs <;> omega
  have mono : ∀ i j : Fin N, i ≤ j → Formalism.MainNotions.StandardLattice.blk s k i.1 ≤ Formalism.MainNotions.StandardLattice.blk s k j.1 := by
    intro i j h
    have h' : i.1 ≤ j.1 := h
    unfold Formalism.MainNotions.StandardLattice.blk
    split_ifs <;> omega
  have hL : Formalism.MainNotions.StandardLattice.IsRowLev k s A ↔
      ((∀ i j : Fin N, j < i → A i j = 0) ∧ (∀ i, A i i = 1) ∧
        ∀ i j : Fin N, j.1 = s + k → s ≤ i.1 → i.1 < s + k → A i j = 0) := by
    unfold Formalism.MainNotions.StandardLattice.IsRowLev
    constructor
    · rintro ⟨ha, hb, hc, hd⟩
      refine ⟨fun i j hij => ?_, hb, fun i j hj h1 h2 => ?_⟩
      · rcases lt_or_eq_of_le (mono j i hij.le) with h | h
        · exact ha i j h
        · exact hc i j h.symm hij
      · exact hd i j hj (fun e => by subst e; omega) ((key i).2 ⟨h1, by omega⟩)
    · rintro ⟨hl, hb, hd⟩
      refine ⟨fun i j h => hl i j ?_, hb, fun i j _ h => hl i j h, fun i j hj hij hi => ?_⟩
      · by_contra hc
        push Not at hc
        exact absurd (mono i j hc) (not_le.2 h)
      · have h5 := (key i).1 hi
        have hne : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
        exact hd i j hj h5.1 (by omega)
  rw [hL]
  constructor
  · rintro ⟨hl, hd1, hd⟩
    have hBr := rows_unitri B A h' 0 (fun i _ => ⟨hd1 i, fun j hj => hl i j hj⟩)
    refine ⟨fun j _ i hij => ?_, fun j hj i hi => ?_, fun i _ j hij => ?_⟩
    · rcases eq_or_lt_of_le (not_lt.1 hij) with e | e
      · subst e; simp [hd1]
      · rw [Matrix.sub_apply, Matrix.one_apply_ne e.ne', hl i j e, sub_zero]
    · by_cases e : i = j
      · subst e; simp [hd1]
      · rw [Matrix.sub_apply, Matrix.one_apply_ne e, sub_zero]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne e) with h1 | h1
        · exact hd i j hj (by omega) (by omega)
        · exact hl i j h1
    · rcases eq_or_lt_of_le (not_lt.1 hij) with e | e
      · subst e; simp [(hBr j (Nat.zero_le _)).1]
      · rw [Matrix.sub_apply, Matrix.one_apply_ne e.ne', (hBr i (Nat.zero_le _)).2 j e, sub_zero]
  · rintro ⟨h1, h2, h3⟩
    have hB : ∀ i : Fin N, s + k ≤ i.1 → B i i = 1 ∧ ∀ j, j < i → B i j = 0 := by
      intro i hi
      refine ⟨?_, fun j hj => ?_⟩
      · have h5 := h3 i hi i (lt_irrefl _)
        rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h5
      · have h5 := h3 i hi j (not_lt.2 hj.le)
        rwa [Matrix.sub_apply, Matrix.one_apply_ne hj.ne', sub_zero] at h5
    have hA := rows_unitri A B h (s + k) hB
    have c1 : ∀ j : Fin N, j.1 < s + k → A j j = 1 := fun j hj => by
      have h5 := h1 j hj j (lt_irrefl _)
      rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h5
    have c2 : ∀ i j : Fin N, j.1 < s + k → j < i → A i j = 0 := fun i j hj hji => by
      have h5 := h1 j hj i (not_lt.2 hji.le)
      rwa [Matrix.sub_apply, Matrix.one_apply_ne hji.ne', sub_zero] at h5
    refine ⟨fun i j hji => ?_, fun i => ?_, fun i j hj hs hi => ?_⟩
    · by_cases hj : j.1 < s + k
      · exact c2 i j hj hji
      · have h6 : j.1 < i.1 := hji
        exact (hA i (by omega)).2 j hji
    · by_cases hi : i.1 < s + k
      · exact c1 i hi
      · exact (hA i (by omega)).1
    · have h5 := h2 j hj i (by omega)
      have hne : i ≠ j := fun e => by subst e; omega
      rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h5
end GlobalTheory.RowIndex
