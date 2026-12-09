-- Prove2me | solution 1 for FranklWang2026.fact_3_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:56:58.49975+00:00
-- url     : https://prove2.me/submissions/adb6a1c1-3d0c-46a0-8ad3-727037e11ff8

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
namespace FranklWang2026

open Finset

lemma fw33_key {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (hF : IsDownset F)
    (i : α) (T : Finset α) (hi : i ∈ T) :
    ∑ A ∈ F, walsh T A =
      ∑ A ∈ (F.filter (fun A => i ∉ A)).filter (fun A => insert i A ∉ F), walsh T A := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun A => i ∈ A)]
  have h1 : ∑ A ∈ F.filter (fun A => i ∈ A), walsh T A =
      ∑ A ∈ (F.filter (fun A => i ∉ A)).filter (fun A => insert i A ∈ F), -walsh T A := by
    apply Finset.sum_nbij' (fun A => A.erase i) (fun A => insert i A)
    · intro A hA
      simp only [mem_filter] at hA ⊢
      refine ⟨⟨hF A hA.1 _ (erase_subset _ _), notMem_erase _ _⟩, ?_⟩
      rw [insert_erase hA.2]; exact hA.1
    · intro A hA
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.2, mem_insert_self _ _⟩
    · intro A hA
      simp only [mem_filter] at hA
      exact insert_erase hA.2
    · intro A hA
      simp only [mem_filter] at hA
      exact erase_insert hA.1.2
    · intro A hA
      simp only [mem_filter] at hA
      have hc : (T ∩ A).card = (T ∩ A.erase i).card + 1 := by
        rw [inter_erase, card_erase_of_mem (mem_inter.2 ⟨hi, hA.2⟩)]
        have : 0 < (T ∩ A).card := card_pos.2 ⟨i, mem_inter.2 ⟨hi, hA.2⟩⟩
        omega
      simp only [walsh, hc, pow_succ]; ring
  rw [h1, Finset.sum_neg_distrib,
    ← Finset.sum_filter_add_sum_filter_not (F.filter (fun A => i ∉ A)) (fun A => insert i A ∈ F)]
  ring

theorem fact_3_3_sol {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (hF : IsDownset F) (S : Finset α) (i : α)
    (hi : i ∈ S) : |fourier F S| ≤ fourier F {i} := by
  unfold fourier
  rw [fw33_key F hF i S hi, fw33_key F hF i {i} (mem_singleton_self i)]
  have hpos : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  rw [abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro A hA
  simp only [mem_filter] at hA
  have : ({i} ∩ A : Finset α) = ∅ := by
    rw [singleton_inter_of_notMem hA.1.2]
  simp [walsh, this]

end FranklWang2026

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (hF : FranklWang2026.IsDownset F) (S : Finset α) (i : α)
    (hi : i ∈ S) : |FranklWang2026.fourier F S| ≤ FranklWang2026.fourier F {i} :=
  FranklWang2026.fact_3_3_sol F hF S i hi
