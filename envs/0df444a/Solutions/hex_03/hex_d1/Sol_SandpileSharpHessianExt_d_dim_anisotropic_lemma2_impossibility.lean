-- Prove2me | solution 1 for SandpileSharpHessianExt.d_dim_anisotropic_lemma2_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:15:53.818929+00:00
-- url     : https://prove2.me/submissions/028c80f4-139e-4c89-8cd6-cfc8dcc90e9d

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_48.hex_f5.Thm_SandpileSharpHessianExt_addBasis_cancel
import Theorems.hex_d3.hex_3b.Thm_SandpileSharpHessianExt_addBasis_cancel_neg
import Theorems.hex_b5.hex_d7.Thm_SandpileSharpHessianExt_addBasis_comm
import Theorems.hex_b9.hex_df.Thm_SandpileSharpHessianExt_addBasis_twice
import Theorems.hex_1c.hex_79.Thm_SandpileSharpHessianExt_nonneg_of_gt_neg_two_S
import Theorems.hex_0b.hex_81.Thm_SandpileSharpHessianExt_pos_of_gt_zero_two_S
import Theorems.hex_0e.hex_e4.Thm_SandpileSharpHessianExt_sumFin_ge_elem

open SandpileSharpHessianExt

theorem solution
    {d : Nat} (i j : Fin d) (hij : i ≠ j)
    (S : Int) (hS : 1 ≤ S)
    (B : Fin d → Fin d → Int)
    (hB_sym : ∀ u v, B u v = B v u)
    (b : Fin d → Int)
    (hb_lo : ∀ k, -S ≤ 2 * b k) (hb_hi : ∀ k, 2 * b k ≤ S)
    (hdiag_ring1 : ∀ k, -S < B k k)
    (hBii : -S < 2 * B i i)
    (hBjj : -S < 2 * B j j)
    (h_ij_plus : -2 * S < B i i + B j j + 2 * B i j)
    (h_ij_minus : 0 < B i i + B j j - 2 * B i j)
    (h_trans_ip : ∀ k, k ≠ i → k ≠ j → -S < B i i + B k k + 2 * B i k)
    (h_trans_im : ∀ k, k ≠ i → k ≠ j → -S < B i i + B k k - 2 * B i k)
    (h_trans_jp : ∀ k, k ≠ i → k ≠ j → -S < B j j + B k k + 2 * B j k)
    (h_trans_jm : ∀ k, k ≠ i → k ≠ j → -S < B j j + B k k - 2 * B j k)
    (g : (Fin d → Int) → Int)
    (hg0 : g (zeroVec d) = 0)
    (hsup0 : neighborSum g (zeroVec d) ≤ 2 * (d : Int) * g (zeroVec d))
    (hsup_ei : neighborSum g (addBasis (zeroVec d) i 1) ≤ 2 * (d : Int) * g (addBasis (zeroVec d) i 1))
    (hsup_mei : neighborSum g (addBasis (zeroVec d) i (-1)) ≤ 2 * (d : Int) * g (addBasis (zeroVec d) i (-1)))
    (hsup_ej : neighborSum g (addBasis (zeroVec d) j 1) ≤ 2 * (d : Int) * g (addBasis (zeroVec d) j 1))
    (hsup_mej : neighborSum g (addBasis (zeroVec d) j (-1)) ≤ 2 * (d : Int) * g (addBasis (zeroVec d) j (-1)))
    (hlb_ring1_p : ∀ k, B k k + 2 * b k ≤ 2 * S * g (addBasis (zeroVec d) k 1))
    (hlb_ring1_m : ∀ k, B k k - 2 * b k ≤ 2 * S * g (addBasis (zeroVec d) k (-1)))
    (hlb_2e_p : ∀ k, 4 * B k k + 4 * b k ≤ 2 * S * g (addBasis (zeroVec d) k 2))
    (hlb_2e_m : ∀ k, 4 * B k k - 4 * b k ≤ 2 * S * g (addBasis (zeroVec d) k (-2)))
    (hlb_pair : ∀ (u v : Fin d) (su sv : Int), u ≠ v → (su = 1 ∨ su = -1) → (sv = 1 ∨ sv = -1) →
      B u u + B v v + 2 * su * sv * B u v + 2 * su * b u + 2 * sv * b v ≤
      2 * S * g (addBasis (addBasis (zeroVec d) u su) v sv)) :
    False := by
  have hr1_p : ∀ k, 0 ≤ g (addBasis (zeroVec d) k 1) := fun k =>
    nonneg_of_gt_neg_two_S hS (by have := hdiag_ring1 k; have := hb_lo k; have := hlb_ring1_p k; omega)
  have hr1_m : ∀ k, 0 ≤ g (addBasis (zeroVec d) k (-1)) := fun k =>
    nonneg_of_gt_neg_two_S hS (by have := hdiag_ring1 k; have := hb_hi k; have := hlb_ring1_m k; omega)
  have hpair_r1_nonneg : ∀ k, 0 ≤ g (addBasis (zeroVec d) k 1) + g (addBasis (zeroVec d) k (-1)) :=
    fun k => by have := hr1_p k; have := hr1_m k; omega
  have hr1_zero : ∀ k, g (addBasis (zeroVec d) k 1) = 0 ∧ g (addBasis (zeroVec d) k (-1)) = 0 := by
    intro k
    have hge := sumFin_ge_elem hpair_r1_nonneg k
    have hle0 : neighborSum g (zeroVec d) ≤ 0 := by
      rw [hg0, Int.mul_zero] at hsup0
      exact hsup0
    have h1 := hr1_p k; have h2 := hr1_m k
    unfold neighborSum at hle0
    omega
  have hgei_0 : g (addBasis (zeroVec d) i 1) = 0 := (hr1_zero i).1
  have hgmei_0 : g (addBasis (zeroVec d) i (-1)) = 0 := (hr1_zero i).2
  have hgej_0 : g (addBasis (zeroVec d) j 1) = 0 := (hr1_zero j).1
  have hgmej_0 : g (addBasis (zeroVec d) j (-1)) = 0 := (hr1_zero j).2
  have hji : j ≠ i := fun h => hij h.symm
  have hBji : B j i = B i j := hB_sym j i
  have h21 : (2 : Int) * 1 = 2 := rfl
  have h2m1 : (2 : Int) * (-1) = -2 := rfl
  by_cases hdiff : 0 ≤ b i - b j
  · have hg_imj : 1 ≤ g (addBasis (addBasis (zeroVec d) i 1) j (-1)) := by
      have hlb := hlb_pair i j 1 (-1) hij (Or.inl rfl) (Or.inr rfl)
      exact pos_of_gt_zero_two_S hS (by omega)
    by_cases hsum : 0 ≤ b i + b j
    · have hg_ipj : 0 ≤ g (addBasis (addBasis (zeroVec d) i 1) j 1) := by
        have hlb := hlb_pair i j 1 1 hij (Or.inl rfl) (Or.inl rfl)
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_2ei : 0 ≤ g (addBasis (addBasis (zeroVec d) i 1) i 1) := by
        rw [addBasis_twice, h21]
        have hlb := hlb_2e_p i
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_ei_m : g (addBasis (addBasis (zeroVec d) i 1) i (-1)) = 0 := by
        rw [addBasis_cancel]; exact hg0
      have hall_nn : ∀ k, 0 ≤ g (addBasis (addBasis (zeroVec d) i 1) k 1) +
                              g (addBasis (addBasis (zeroVec d) i 1) k (-1)) := by
        intro k
        by_cases hki : k = i
        · subst hki; omega
        · by_cases hkj : k = j
          · subst hkj; omega
          · have h1 : 0 ≤ g (addBasis (addBasis (zeroVec d) i 1) k 1) := by
              have hlb := hlb_pair i k 1 1 (fun h => hki h.symm) (Or.inl rfl) (Or.inl rfl)
              have ht := h_trans_ip k hki hkj; have hbk := hb_lo k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            have h2 : 0 ≤ g (addBasis (addBasis (zeroVec d) i 1) k (-1)) := by
              have hlb := hlb_pair i k 1 (-1) (fun h => hki h.symm) (Or.inl rfl) (Or.inr rfl)
              have ht := h_trans_im k hki hkj; have hbk := hb_hi k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            omega
      have hge_j := sumFin_ge_elem hall_nn j
      unfold neighborSum at hsup_ei
      rw [hgei_0, Int.mul_zero] at hsup_ei
      omega
    · have hg_mimj : 0 ≤ g (addBasis (addBasis (zeroVec d) j (-1)) i (-1)) := by
        have hlb := hlb_pair j i (-1) (-1) hji (Or.inr rfl) (Or.inr rfl)
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_m2ej : 0 ≤ g (addBasis (addBasis (zeroVec d) j (-1)) j (-1)) := by
        rw [addBasis_twice, h2m1]
        have hlb := hlb_2e_m j
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_mej_p : g (addBasis (addBasis (zeroVec d) j (-1)) j 1) = 0 := by
        rw [addBasis_cancel_neg]; exact hg0
      have hg_imj' : 1 ≤ g (addBasis (addBasis (zeroVec d) j (-1)) i 1) := by
        rw [addBasis_comm hji]; exact hg_imj
      have hall_nn : ∀ k, 0 ≤ g (addBasis (addBasis (zeroVec d) j (-1)) k 1) +
                              g (addBasis (addBasis (zeroVec d) j (-1)) k (-1)) := by
        intro k
        by_cases hkj : k = j
        · subst hkj; omega
        · by_cases hki : k = i
          · subst hki; omega
          · have h1 : 0 ≤ g (addBasis (addBasis (zeroVec d) j (-1)) k 1) := by
              have hlb := hlb_pair j k (-1) 1 (fun h => hkj h.symm) (Or.inr rfl) (Or.inl rfl)
              have ht := h_trans_jm k hki hkj; have hbk := hb_lo k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            have h2 : 0 ≤ g (addBasis (addBasis (zeroVec d) j (-1)) k (-1)) := by
              have hlb := hlb_pair j k (-1) (-1) (fun h => hkj h.symm) (Or.inr rfl) (Or.inr rfl)
              have ht := h_trans_jp k hki hkj; have hbk := hb_hi k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            omega
      have hge_i := sumFin_ge_elem hall_nn i
      unfold neighborSum at hsup_mej
      rw [hgmej_0, Int.mul_zero] at hsup_mej
      omega
  · have hg_jmi : 1 ≤ g (addBasis (addBasis (zeroVec d) j 1) i (-1)) := by
      have hlb := hlb_pair j i 1 (-1) hji (Or.inl rfl) (Or.inr rfl)
      exact pos_of_gt_zero_two_S hS (by omega)
    by_cases hsum : 0 ≤ b i + b j
    · have hg_jpi : 0 ≤ g (addBasis (addBasis (zeroVec d) j 1) i 1) := by
        have hlb := hlb_pair j i 1 1 hji (Or.inl rfl) (Or.inl rfl)
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_2ej : 0 ≤ g (addBasis (addBasis (zeroVec d) j 1) j 1) := by
        rw [addBasis_twice, h21]
        have hlb := hlb_2e_p j
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_ej_m : g (addBasis (addBasis (zeroVec d) j 1) j (-1)) = 0 := by
        rw [addBasis_cancel]; exact hg0
      have hall_nn : ∀ k, 0 ≤ g (addBasis (addBasis (zeroVec d) j 1) k 1) +
                              g (addBasis (addBasis (zeroVec d) j 1) k (-1)) := by
        intro k
        by_cases hkj : k = j
        · subst hkj; omega
        · by_cases hki : k = i
          · subst hki; omega
          · have h1 : 0 ≤ g (addBasis (addBasis (zeroVec d) j 1) k 1) := by
              have hlb := hlb_pair j k 1 1 (fun h => hkj h.symm) (Or.inl rfl) (Or.inl rfl)
              have ht := h_trans_jp k hki hkj; have hbk := hb_lo k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            have h2 : 0 ≤ g (addBasis (addBasis (zeroVec d) j 1) k (-1)) := by
              have hlb := hlb_pair j k 1 (-1) (fun h => hkj h.symm) (Or.inl rfl) (Or.inr rfl)
              have ht := h_trans_jm k hki hkj; have hbk := hb_hi k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            omega
      have hge_i := sumFin_ge_elem hall_nn i
      unfold neighborSum at hsup_ej
      rw [hgej_0, Int.mul_zero] at hsup_ej
      omega
    · have hg_mimj : 0 ≤ g (addBasis (addBasis (zeroVec d) i (-1)) j (-1)) := by
        have hlb := hlb_pair i j (-1) (-1) hij (Or.inr rfl) (Or.inr rfl)
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_m2ei : 0 ≤ g (addBasis (addBasis (zeroVec d) i (-1)) i (-1)) := by
        rw [addBasis_twice, h2m1]
        have hlb := hlb_2e_m i
        exact nonneg_of_gt_neg_two_S hS (by omega)
      have hg_mei_p : g (addBasis (addBasis (zeroVec d) i (-1)) i 1) = 0 := by
        rw [addBasis_cancel_neg]; exact hg0
      have hg_jmi' : 1 ≤ g (addBasis (addBasis (zeroVec d) i (-1)) j 1) := by
        rw [addBasis_comm hij]; exact hg_jmi
      have hall_nn : ∀ k, 0 ≤ g (addBasis (addBasis (zeroVec d) i (-1)) k 1) +
                              g (addBasis (addBasis (zeroVec d) i (-1)) k (-1)) := by
        intro k
        by_cases hki : k = i
        · subst hki; omega
        · by_cases hkj : k = j
          · subst hkj; omega
          · have h1 : 0 ≤ g (addBasis (addBasis (zeroVec d) i (-1)) k 1) := by
              have hlb := hlb_pair i k (-1) 1 (fun h => hki h.symm) (Or.inr rfl) (Or.inl rfl)
              have ht := h_trans_im k hki hkj; have hbk := hb_lo k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            have h2 : 0 ≤ g (addBasis (addBasis (zeroVec d) i (-1)) k (-1)) := by
              have hlb := hlb_pair i k (-1) (-1) (fun h => hki h.symm) (Or.inr rfl) (Or.inr rfl)
              have ht := h_trans_ip k hki hkj; have hbk := hb_hi k
              exact nonneg_of_gt_neg_two_S hS (by omega)
            omega
      have hge_j := sumFin_ge_elem hall_nn j
      unfold neighborSum at hsup_mei
      rw [hgmei_0, Int.mul_zero] at hsup_mei
      omega
