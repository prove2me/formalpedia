-- Prove2me | solution 1 for FranklWang2026.fourier_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:24:49.874758+00:00
-- url     : https://prove2.me/submissions/755e967a-2daa-490b-99ab-b8efbb2f38b9

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
namespace FranklWang2026
end FranklWang2026
open Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (i : α) :
    FranklWang2026.fourier F {i} = ((F.card : ℝ) - 2 * FranklWang2026.deg F i) / 2 ^ Fintype.card α := by
  unfold FranklWang2026.fourier
  congr 1
  have hw : ∀ A : Finset α, FranklWang2026.walsh {i} A = if i ∈ A then -1 else 1 := by
    intro A
    unfold FranklWang2026.walsh
    split_ifs with h
    · rw [Finset.singleton_inter_of_mem h, Finset.card_singleton, pow_one]
    · rw [Finset.singleton_inter_of_notMem h, Finset.card_empty, pow_zero]
  simp_rw [hw]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := F) (p := fun A => i ∈ A)
  unfold FranklWang2026.deg
  have : ((F.filter (fun A => i ∉ A)).card : ℝ) = F.card - (F.filter (fun A => i ∈ A)).card := by
    rw [← hc]; push_cast; ring
  rw [this]; ring
