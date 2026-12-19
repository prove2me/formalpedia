-- Prove2me | solution 1 for AutobidInapprox.existence_no_competition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:26:28.522934+00:00
-- url     : https://prove2.me/submissions/e8a9d145-2c45-4349-bcd8-943723c070c5

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [DecidableEq N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve)
    (w : S → N) (hw : ∀ j i, i ≠ w j → I.val i j = 0) :
    I.IsEquilibrium (fun _ => I.M) (fun i j => if i = w j then 1 else 0) ∧
      ∀ j, I.price (fun _ => I.M) (w j) j = 0 := by
  obtain ⟨hval, hM, -, -⟩ := hV
  have heff : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, hNR.1 j, hNR.2 i j]
  have hbid : ∀ i j, I.bid (fun _ => I.M) i j = I.M * I.val i j := fun _ _ => rfl
  have hprice : ∀ j, I.price (fun _ => I.M) (w j) j = 0 := by
    intro j
    unfold Instance.price
    rw [heff]
    apply le_antisymm
    · rw [max_le_iff]
      refine ⟨le_rfl, ?_⟩
      unfold Instance.highestOther
      rw [Finset.fold_max_le]
      refine ⟨le_rfl, fun i' hi' => ?_⟩
      have hne : i' ≠ w j := by simpa using hi'
      rw [hbid, hw j i' hne, mul_zero]
    · exact le_max_left _ _
  refine ⟨⟨fun _ => ⟨hM, le_rfl⟩, fun i j => ?_, fun i j hx => ?_, fun j => ?_, fun i => ?_,
    fun i hi => absurd rfl hi⟩, hprice⟩
  · simp only; split_ifs <;> norm_num
  · have hi : i = w j := by by_contra h; simp [h] at hx
    subst hi
    refine ⟨fun i' => ?_, by rw [heff, hbid]; exact mul_nonneg (by linarith) (hval _ _)⟩
    by_cases h : i' = w j
    · rw [h]
    · rw [hbid, hbid, hw j i' h, mul_zero]; exact mul_nonneg (by linarith) (hval _ _)
  · have hs : ∑ i, (if i = w j then (1 : ℝ) else 0) = 1 := by simp
    exact ⟨hs.le, fun h => absurd h (by rw [hs]; exact lt_irrefl 1)⟩
  · refine Finset.sum_le_sum fun j _ => ?_
    simp only; split_ifs with h
    · subst h; rw [hprice]; simpa using hval _ _
    · simp
