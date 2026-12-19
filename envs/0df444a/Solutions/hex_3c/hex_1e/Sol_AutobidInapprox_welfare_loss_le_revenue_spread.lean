-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_revenue_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:21:34.06782+00:00
-- url     : https://prove2.me/submissions/b9889c45-e62d-43ec-a601-1c69dc277447

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace WLRS

theorem split_at {N : Type} [Fintype N] (f : N → ℝ) (i0 : N) :
    ∑ w, f w = f i0 + ∑ w, (if w = i0 then 0 else f w) := by
  have h : ∀ w, f w = (if w = i0 then f w else 0) + (if w = i0 then 0 else f w) := by
    intro w; split_ifs <;> simp
  calc ∑ w, f w = ∑ w, ((if w = i0 then f w else 0) + (if w = i0 then 0 else f w)) :=
        Finset.sum_congr rfl fun w _ => h w
    _ = ∑ w, (if w = i0 then f w else 0) + ∑ w, (if w = i0 then 0 else f w) :=
        Finset.sum_add_distrib
    _ = f i0 + ∑ w, (if w = i0 then 0 else f w) := by
        rw [Finset.sum_ite_eq']; simp

end WLRS

open WLRS

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.optAllocWelfare - I.welfare x) ≤ (κ - 1) * I.revenue m x := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
  -- every item is fully allocated
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  -- the top value of each item and a bidder attaining it
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  -- (1) every allocation has welfare at most Σ_j vmax j
  have hopt : I.optAllocWelfare ≤ ∑ j, vmax j := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩
      unfold Instance.welfare
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * vmax j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle_vmax i j) (hy.1 i j).1
        _ = vmax j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- per-item quantities
  set A : S → ℝ := fun j => x (istar j) j * I.val (istar j) j with hA
  set B : S → ℝ := fun j => ∑ w, (if w = istar j then 0 else x w j * I.val w j) with hB
  set P : S → ℝ := fun j => ∑ w, (if w = istar j then 0 else x w j * I.highestOther m w j) with hP
  have hsplitV : ∀ j, ∑ w, x w j * I.val w j = A j + B j := by
    intro j
    simp only [hA, hB]
    exact split_at (fun w => x w j * I.val w j) (istar j)
  have hPle : ∀ j, P j ≤ ∑ w, x w j * I.highestOther m w j := by
    intro j
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact mul_nonneg (hx w j).1 (hho0 w j)
    · exact le_rfl
  have hB0 : ∀ j, 0 ≤ B j := fun j =>
    Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j).1 (hv w j)
  -- (2) vmax j ≤ A j + P j
  have hitem : ∀ j, vmax j ≤ A j + P j := by
    intro j
    have hbid : ∀ w, w ≠ istar j → vmax j ≤ I.highestOther m w j := by
      intro w hw
      have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
        (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
          Finset.mem_univ _⟩, le_rfl⟩)
      have hbv : I.val (istar j) j ≤ I.bid m (istar j) j := by
        unfold Instance.bid
        nlinarith [(hm (istar j)).1, hv (istar j) j]
      rw [hstar j]; linarith
    calc vmax j = ∑ w, x w j * vmax j := by rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ = x (istar j) j * vmax j + ∑ w, (if w = istar j then 0 else x w j * vmax j) :=
        split_at (fun w => x w j * vmax j) (istar j)
      _ ≤ A j + P j := by
        apply add_le_add
        · simp only [hA]; rw [hstar j]
        · refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with hw
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_left (hbid w hw) (hx w j).1
  -- (2') vmax j ≤ A j + κ * B j
  have hitem2 : ∀ j, vmax j ≤ A j + κ * B j := by
    intro j
    calc vmax j = ∑ w, x w j * vmax j := by rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ = x (istar j) j * vmax j + ∑ w, (if w = istar j then 0 else x w j * vmax j) :=
        split_at (fun w => x w j * vmax j) (istar j)
      _ ≤ A j + κ * B j := by
        apply add_le_add
        · simp only [hA]; rw [hstar j]
        · simp only [hB]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with hw
          · simp
          · rcases (hx w j).1.lt_or_eq with hpos | h0
            · have ht := (htop w j hpos).1 (istar j)
              unfold Instance.bid at ht
              have hv' : vmax j ≤ κ * I.val w j := by
                rw [hstar j]
                have hk := hκ w (istar j)
                have hmi := (hm (istar j)).1
                have h2 : m (istar j) * I.val (istar j) j ≤ κ * m (istar j) * I.val w j :=
                  le_trans ht (mul_le_mul_of_nonneg_right hk (hv w j))
                have h3 : m (istar j) * I.val (istar j) j ≤ m (istar j) * (κ * I.val w j) := by
                  linarith
                exact le_of_mul_le_mul_left h3 (by linarith)
              nlinarith [(hx w j).1]
            · rw [← h0]; simp
  -- (3) if no non-optimal winner gets value, the competing prices vanish
  have hzero : ∀ j, B j = 0 → P j = 0 := by
    intro j hBj
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
      show 0 ≤ (if w = istar j then 0 else x w j * I.val w j)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j).1 (hv w j))).1 hBj
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rfl
    · have hw0 := hterm w (Finset.mem_univ _)
      rw [if_neg hw] at hw0
      rcases (hx w j).1.lt_or_eq with hxpos | hx0
      · have hvw : I.val w j = 0 := by
          rcases mul_eq_zero.1 hw0 with h | h
          · linarith
          · exact h
        have htw := (htop w j hxpos).1
        have hho : I.highestOther m w j ≤ 0 := by
          refine (Finset.fold_max_le _).2 ⟨le_rfl, fun i' _ => ?_⟩
          have := htw i'
          unfold Instance.bid at this ⊢
          rw [hvw, mul_zero] at this
          exact this
        have : I.highestOther m w j = 0 := le_antisymm hho (hho0 w j)
        rw [this, mul_zero]
      · rw [← hx0, zero_mul]
  -- global accounting
  have hwel : I.welfare x = ∑ j, (A j + B j) := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hsplitV j
  have hrev : ∑ w, ∑ j, x w j * I.highestOther m w j ≤ I.welfare x := by
    unfold Instance.welfare
    refine Finset.sum_le_sum fun w _ => ?_
    have := hros w
    simp only [hprice] at this
    exact this
  have hPsum : ∑ j, P j ≤ I.welfare x := by
    calc ∑ j, P j ≤ ∑ j, ∑ w, x w j * I.highestOther m w j := Finset.sum_le_sum fun j _ => hPle j
      _ = ∑ w, ∑ j, x w j * I.highestOther m w j := Finset.sum_comm
      _ ≤ I.welfare x := hrev
  have hOPT : I.optAllocWelfare ≤ ∑ j, A j + ∑ j, P j := by
    calc I.optAllocWelfare ≤ ∑ j, vmax j := hopt
      _ ≤ ∑ j, (A j + P j) := Finset.sum_le_sum fun j _ => hitem j
      _ = ∑ j, A j + ∑ j, P j := Finset.sum_add_distrib
  have hwel' : I.welfare x = ∑ j, A j + ∑ j, B j := by rw [hwel, Finset.sum_add_distrib]
  have hOPT2 : I.optAllocWelfare ≤ ∑ j, A j + κ * ∑ j, B j := by
    calc I.optAllocWelfare ≤ ∑ j, vmax j := hopt
      _ ≤ ∑ j, (A j + κ * B j) := Finset.sum_le_sum fun j _ => hitem2 j
      _ = ∑ j, A j + κ * ∑ j, B j := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hκ1 : 1 ≤ κ := by
    have h := hκ (Classical.arbitrary N) (Classical.arbitrary N)
    have hm1 := (hm (Classical.arbitrary N)).1
    nlinarith
  have hB0' : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB0 j
  have hrevEq : I.revenue m x = ∑ w, ∑ j, x w j * I.highestOther m w j := by
    unfold Instance.revenue
    simp only [hprice]
  have hPrev : ∑ j, P j ≤ I.revenue m x := by
    rw [hrevEq]
    calc ∑ j, P j ≤ ∑ j, ∑ w, x w j * I.highestOther m w j := Finset.sum_le_sum fun j _ => hPle j
      _ = ∑ w, ∑ j, x w j * I.highestOther m w j := Finset.sum_comm
  have l1 : I.optAllocWelfare - I.welfare x ≤ I.revenue m x - ∑ j, B j := by linarith
  have l2 : I.optAllocWelfare - I.welfare x ≤ (κ - 1) * ∑ j, B j := by linarith
  have k1 := mul_le_mul_of_nonneg_left l1 (show (0:ℝ) ≤ κ - 1 by linarith)
  nlinarith [k1, l2]
