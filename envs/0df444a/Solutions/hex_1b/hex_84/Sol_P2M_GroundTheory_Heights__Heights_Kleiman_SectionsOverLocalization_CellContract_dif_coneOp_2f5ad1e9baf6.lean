-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_coneOp_2f5ad1e9baf6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:19.759789+00:00
-- url     : https://prove2.me/submissions/9c90b0b7-cfcd-48ed-bd0d-231ec8abf1bc

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_26.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_of_ne_a309565ccf21
import Theorems.hex_e7.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_self_aba04919264c
import Theorems.hex_44.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_subset_5ab44df94f4b
import Theorems.hex_64.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_two_le_card_0f4566169851
import Theorems.hex_b5.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_sign_swap_54424e0d2f2e
import Theorems.hex_e2.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_mul_self_4c5c5414d833
import Theorems.hex_46.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_pair_0e958eebbce2
import Theorems.hex_91.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_self_208fd6adf830
import Theorems.hex_7a.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_of_ne_e0f2e14243a2
import Theorems.hex_c0.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_subset_addC_0e65ce656833
import Theorems.hex_b4.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_addC_e4bc0f6554fe
import Theorems.hex_94.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_rem_c1635c43e4a5
import Theorems.hex_e7.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_addC_comm_d7f341b911f4
import Theorems.hex_ce.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_mem_293de974b8f0
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_not_mem_8e82f9d38b04
import Theorems.hex_75.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_sum_addC_f0c7df9991f4
import Theorems.hex_3d.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_good_9aa9a6c656ed
import Theorems.hex_bc.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_not_0c83cc6a2c70
import Theorems.hex_8f.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_good_6f998ec89b55
import Theorems.hex_dc.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_not_60bad11343dc
import Theorems.hex_b3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_good_5585c221903b
import Theorems.hex_a9.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
import Theorems.hex_18.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_rem_2d0ce8ab1e65
import Theorems.hex_2b.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_addC_853e6c7feb18
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {f : (∀ k, Finset (ι k)) → Ω} (hf : Supp y f) (k : K)
    (I : ∀ k, Finset (ι k)) :
    dif y (coneOp y c k f) I + coneOp y c k (dif y f) I = f I - projOp y c {k} f I := by
  by_cases hI : Good y I
  swap
  · rw [dif_of_not hI, coneOp_of_not (fun h => hI h.1), projOp_of_not (fun h => hI h.1), hf I hI]
    simp
  by_cases hck : c k ∈ I k
  · rw [coneOp_of_not (fun h => h.2 hck), add_zero, dif_of_good hI]
    rw [Finset.sum_eq_single k]
    rotate_left
    · intro l _ hl
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coneOp_of_not, smul_zero]
      rintro ⟨-, h⟩
      exact h (by rw [rem_apply_of_ne i (Ne.symm hl)]; exact hck)
    · intro h; exact absurd (Finset.mem_univ k) h
    rw [Finset.sum_eq_single (c k)]
    rotate_left
    · intro i _ hne
      rw [coneOp_of_not, smul_zero]
      rintro ⟨-, h⟩
      exact h (by rw [rem_apply_self]; exact Finset.mem_erase.2 ⟨Ne.symm hne, hck⟩)
    · intro h; exact absurd hck h
    by_cases hne : ((I k).erase (c k)).Nonempty
    · have hnin : c k ∉ rem I ⟨k, c k⟩ k := by rw [rem_apply_self]; exact Finset.notMem_erase _ _
      rw [coneOp_of_good (good_rem hI hne) hnin, addC_rem hck, smul_smul, faceSign_mul_self, one_smul]
      have hP : projOp y c {k} f I = 0 := projOp_of_not fun h => by
        have h1 := two_le_card hck hne
        have h2 := h.2 k (Finset.mem_singleton_self k)
        omega
      rw [hP, sub_zero]
    · have hg : ¬ Good y (rem I ⟨k, c k⟩) := fun h => hne (by simpa [rem_apply_self] using h.1 k)
      rw [coneOp_of_not (fun h => hg h.1), smul_zero]
      have hempty : (I k).erase (c k) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      have hIk : I k = {c k} := Finset.eq_singleton_iff_unique_mem.2 ⟨hck, fun x hx => by
        by_contra h
        have : x ∈ (I k).erase (c k) := Finset.mem_erase.2 ⟨h, hx⟩
        rw [hempty] at this
        exact Finset.notMem_empty _ this⟩
      have hset : setC c {k} I = I := by
        funext j
        by_cases hj : j = k
        · subst hj; rw [setC_apply_mem (Finset.mem_singleton_self _), hIk]
        · rw [setC_apply_not_mem (by simpa using hj)]
      rw [projOp_of_good hI (by simp [hIk]), hset, sub_self]
  · have hJ := good_addC hc hI k
    have key : ∀ l, ∀ i ∈ I l, faceSign I l i • coneOp y c k f (rem I ⟨l, i⟩) +
        faceSign (addC c I k) k (c k) • faceSign (addC c I k) l i • f (rem (addC c I k) ⟨l, i⟩) =
        if (I l).erase i = ∅ ∧ l = k then -f (setC c {k} I) else 0 := by
      intro l i hi
      by_cases hne : ((I l).erase i).Nonempty
      · have hg := good_rem hI hne
        have hnin : c k ∉ rem I ⟨l, i⟩ k := fun h => hck (rem_apply_subset I _ k h)
        have hne' : (⟨l, i⟩ : Σ k, ι k) ≠ ⟨k, c k⟩ := by
          intro h
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
          exact hck (by rw [← eq_of_heq h2]; exact hi)
        have e1 := sign_swap (I := addC c I k) (p := ⟨k, c k⟩) (q := ⟨l, i⟩)
          (show c k ∈ addC c I k k by rw [addC_apply_self]; exact Finset.mem_insert_self _ _)
          (show i ∈ addC c I k l from subset_addC c I k l hi) hne'
          (by rw [rem_addC hck]; exact hg.1)
        dsimp only at e1
        rw [rem_addC hck] at e1
        rw [coneOp_of_good hg hnin, ← rem_addC_comm hi hck, smul_smul, smul_smul, ← add_smul,
          if_neg (fun h => hne.ne_empty h.1)]
        have hε := faceSign_mul_self (addC c I k) k (c k)
        have hσ := faceSign_mul_self (rem (addC c I k) ⟨l, i⟩) k (c k)
        have hsum : faceSign I l i * faceSign (rem (addC c I k) ⟨l, i⟩) k (c k) +
            faceSign (addC c I k) k (c k) * faceSign (addC c I k) l i = 0 := by
          linear_combination (faceSign (addC c I k) k (c k) * faceSign (rem (addC c I k) ⟨l, i⟩) k (c k)) * e1 -
            (faceSign I l i * faceSign (rem (addC c I k) ⟨l, i⟩) k (c k)) * hε -
            (faceSign (addC c I k) k (c k) * faceSign (addC c I k) l i) * hσ
        rw [hsum, zero_smul]
      · have hempty : (I l).erase i = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        have hg : ¬ Good y (rem I ⟨l, i⟩) := fun h => hne (by simpa [rem_apply_self] using h.1 l)
        rw [coneOp_of_not (fun h => hg h.1), smul_zero, zero_add]
        by_cases hlk : l = k
        · subst hlk
          rw [if_pos ⟨hempty, rfl⟩]
          have hIl : I l = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun x hx => by
            by_contra h
            have : x ∈ (I l).erase i := Finset.mem_erase.2 ⟨h, hx⟩
            rw [hempty] at this
            exact Finset.notMem_empty _ this⟩
          have hci : c l ≠ i := fun e => hck (by rw [e]; exact hi)
          have hset : rem (addC c I l) ⟨l, i⟩ = setC c {l} I := by
            funext j
            by_cases hj : j = l
            · subst hj
              rw [rem_apply_self, addC_apply_self, setC_apply_mem (Finset.mem_singleton_self _),
                Finset.erase_insert_of_ne hci, hempty]
              simp
            · rw [rem_apply_of_ne i hj, addC_apply_of_ne c I hj, setC_apply_not_mem (by simpa using hj)]
          have hpair : faceSign (addC c I l) l (c l) * faceSign (addC c I l) l i = -1 :=
            faceSign_pair (by rw [addC_apply_self, hIl]) hci
          rw [hset, smul_smul, hpair, neg_one_smul]
        · rw [if_neg (fun h => hlk h.2)]
          have hbad : ¬ Good y (rem (addC c I k) ⟨l, i⟩) := fun h => hne (by
            have := h.1 l
            rwa [rem_apply_self, addC_apply_of_ne c I hlk] at this)
          rw [hf _ hbad, smul_zero, smul_zero]
    have hsum : ∑ l, ∑ i ∈ I l, (if (I l).erase i = ∅ ∧ l = k then -f (setC c {k} I) else 0) =
        -projOp y c {k} f I := by
      rw [Finset.sum_eq_single k (fun l _ hl => Finset.sum_eq_zero fun i _ => if_neg fun h => hl h.2)
        (fun h => absurd (Finset.mem_univ k) h)]
      by_cases h1 : (I k).card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
        rw [projOp_of_good hI (by simpa using h1), ha, Finset.sum_singleton, Finset.erase_singleton,
          if_pos ⟨rfl, rfl⟩]
      · rw [projOp_of_not (fun h => h1 (h.2 k (Finset.mem_singleton_self k))), neg_zero]
        refine Finset.sum_eq_zero fun i hi => if_neg fun h => ?_
        have h2 := Finset.card_erase_of_mem hi
        rw [h.1, Finset.card_empty] at h2
        have h3 := Finset.card_pos.2 ⟨i, hi⟩
        omega
    rw [dif_of_good hI, coneOp_of_good hI hck, dif_of_good hJ, sum_addC c I k hck, rem_addC hck, smul_add,
      smul_smul, faceSign_mul_self, one_smul, sub_eq_add_neg, ← hsum,
      ← Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl (key l)]
    simp only [Finset.sum_add_distrib, Finset.smul_sum]
    abel
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
