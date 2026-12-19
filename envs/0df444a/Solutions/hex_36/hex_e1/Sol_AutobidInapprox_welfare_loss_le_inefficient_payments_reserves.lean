-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_payments_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:02:27.323485+00:00
-- url     : https://prove2.me/submissions/f39ca2b9-4548-4b9e-8f67-cb9d67edc6fa

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (hm : ∀ i, 1 ≤ m i)
    (x : N → S → ℝ) (hx : ∀ i j, 0 ≤ x i j) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
  rw [opt_alloc_welfare_eq]
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  have hpair : ∀ j w, x w j * (vmax j - I.val w j) ≤
      (if I.val w j < vmax j then x w j * I.price m w j else 0) := by
    intro j w
    split_ifs with hlt
    · have hw : w ≠ istar j := by
        intro h; rw [h, ← hstar j] at hlt; exact lt_irrefl _ hlt
      have hbid : m (istar j) * vmax j ≤ I.price m w j := by
        have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
          (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
            Finset.mem_univ _⟩, le_rfl⟩)
        rw [hstar j]
        exact le_trans hb (le_max_right _ _)
      have hvm : vmax j ≤ m (istar j) * vmax j := by
        have : 0 ≤ vmax j := le_trans (hv w j) (hle_vmax w j)
        nlinarith [hm (istar j)]
      have : vmax j - I.val w j ≤ I.price m w j := by linarith [hv w j]
      exact mul_le_mul_of_nonneg_left this (hx w j)
    · have he : I.val w j = vmax j := le_antisymm (hle_vmax w j) (not_lt.1 hlt)
      rw [he]; simp
  have hL : ∑ j, vmax j - I.welfare x = ∑ j, ∑ w, x w j * (vmax j - I.val w j) := by
    unfold Instance.welfare
    rw [Finset.sum_comm (f := fun i j => x i j * I.val i j), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : vmax j = ∑ w, x w j * vmax j := by rw [← Finset.sum_mul, hfull j, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← this]; ring
  rw [hL, Finset.sum_comm (f := fun w j => if I.val w j < vmax j then x w j * I.price m w j
    else 0)]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => hpair j w
