-- Prove2me | solution 1 for AutobidInapprox.optimal_iff_top_winners
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:13:31.103925+00:00
-- url     : https://prove2.me/submissions/309ca697-ae95-425b-9ced-3161cc0ec706

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (x : N → S → ℝ) (hx : IsAllocation x) :
    I.welfare x = I.optAllocWelfare ↔
      ∀ i j, 0 < x i j → I.val i j = Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) := by
  have hloss := welfare_loss_eq I x hx
  set vb : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
  have hle : ∀ i j, I.val i j ≤ vb j := fun i j =>
    Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
  have hterm : ∀ j i, 0 ≤ x i j * (vb j - I.val i j) := fun j i =>
    mul_nonneg (hx.1 i j).1 (by linarith [hle i j])
  have hinner : ∀ j, 0 ≤ ∑ i, x i j * (vb j - I.val i j) := fun j =>
    Finset.sum_nonneg fun i _ => hterm j i
  constructor
  · intro heq i j hpos
    have h0 : ∑ j, ∑ i, x i j * (vb j - I.val i j) = 0 := by rw [← hloss]; linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hinner j).1 h0 j (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm j i).1 hj i (Finset.mem_univ _)
    rcases mul_eq_zero.1 hij with h | h
    · linarith
    · linarith
  · intro htop
    have h0 : ∑ j, ∑ i, x i j * (vb j - I.val i j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      rcases (hx.1 i j).1.lt_or_eq with hpos | hz
      · rw [htop i j hpos]; simp [hvb]
      · rw [← hz, zero_mul]
    linarith
