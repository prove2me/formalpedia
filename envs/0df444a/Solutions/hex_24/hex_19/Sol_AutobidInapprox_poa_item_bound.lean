-- Prove2me | solution 1 for AutobidInapprox.poa_item_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:45:45.830171+00:00
-- url     : https://prove2.me/submissions/47b7b1fd-e2a7-418f-8734-0e91a885de3a

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (∀ i j, I.val i j ≤ ∑ w, x w j * (I.val w j + I.price m w j)) ∧
    I.revenue m x ≤ I.welfare x := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  refine ⟨fun i' j => ?_, ?_⟩
  · calc I.val i' j = ∑ w, x w j * I.val i' j := by rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ ≤ ∑ w, x w j * (I.val w j + I.price m w j) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [hprice]
        apply mul_le_mul_of_nonneg_left _ (hx w j).1
        by_cases hw : w = i'
        · subst hw; linarith [hho0 w j]
        · have hb : I.bid m i' j ≤ I.highestOther m w j :=
            (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨fun h => hw h.symm,
              Finset.mem_univ _⟩, le_rfl⟩)
          have hbv : I.val i' j ≤ I.bid m i' j := by
            unfold Instance.bid
            nlinarith [(hm i').1, hv i' j]
          linarith [hv w j]
  · unfold Instance.revenue Instance.welfare
    exact Finset.sum_le_sum fun w _ => hros w
