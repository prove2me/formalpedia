-- Prove2me | solution 1 for FranklWang2026.parseval
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:05:27.333318+00:00
-- url     : https://prove2.me/submissions/bbeeb06d-bd32-4a64-a505-42213155be7a

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
open FranklWang2026

open Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) :
    ∑ S : Finset α, fourier F S ^ 2 = density F := by
  classical
  have hw : ∀ S A : Finset α, walsh S A = ∏ i ∈ S, (if i ∈ A then (-1 : ℝ) else 1) := by
    intro S A
    unfold walsh
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.prod_const]
  have horth : ∀ A B : Finset α, ∑ S : Finset α, walsh S A * walsh S B =
      if A = B then (2 : ℝ) ^ Fintype.card α else 0 := by
    intro A B
    simp_rw [hw, ← Finset.prod_mul_distrib]
    rw [show (Finset.univ : Finset (Finset α)) = (Finset.univ : Finset α).powerset from
      Finset.powerset_univ.symm, ← Finset.prod_one_add]
    split_ifs with h
    · subst h
      rw [Finset.prod_congr rfl (fun i _ => show (1 + (if i ∈ A then (-1 : ℝ) else 1) *
        (if i ∈ A then (-1 : ℝ) else 1)) = 2 by split_ifs <;> norm_num)]
      simp [Finset.prod_const, Finset.card_univ]
    · obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ A ↔ x ∈ B) := by
        by_contra hc
        push_neg at hc
        exact h (Finset.ext hc)
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all
  have hsq : ∑ S : Finset α, (∑ A ∈ F, walsh S A) ^ 2 = 2 ^ Fintype.card α * F.card := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun A _ => Finset.sum_comm)]
    simp_rw [horth, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl (fun A hA => if_pos hA)]
    simp [Finset.sum_const, mul_comm]
  unfold FranklWang2026.fourier density
  simp_rw [div_pow]
  rw [← Finset.sum_div, hsq]
  field_simp


