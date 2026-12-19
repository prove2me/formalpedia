-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_revenue_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:31:58.24226+00:00
-- url     : https://prove2.me/submissions/93a880ca-d411-4635-add6-9f0f500ea919

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace AWLS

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

end AWLS

open AWLS

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.welfare y - I.welfare x) ≤ (κ - 1 + β) * I.revenue m x := by
  obtain ⟨hm, hx, htop, hfull1, hros, -⟩ := heq
  have hv : ∀ i j, 0 ≤ I.val i j := hV.1
  have h1β : 0 ≤ 1 - β := by linarith
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  -- the top value of each item and a bidder attaining it
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  -- (1) the welfare of y is at most Σ_j vmax j
  have hopt : I.welfare y ≤ ∑ j, vmax j := by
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
  -- (2') (1 - β) vmax j ≤ (1 - β) A j + M * B j
  have hitem2 : ∀ j, (1 - β) * vmax j ≤ (1 - β) * A j + κ * B j := by
    intro j
    calc (1 - β) * vmax j = ∑ w, x w j * ((1 - β) * vmax j) := by
          rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ = x (istar j) j * ((1 - β) * vmax j)
            + ∑ w, (if w = istar j then 0 else x w j * ((1 - β) * vmax j)) :=
        split_at (fun w => x w j * ((1 - β) * vmax j)) (istar j)
      _ ≤ (1 - β) * A j + κ * B j := by
        apply add_le_add
        · simp only [hA]; rw [hstar j]; ring_nf; exact le_rfl
        · simp only [hB]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with hw
          · simp
          · rcases (hx w j).1.lt_or_eq with hpos | h0
            · have ht := htop w j hpos (istar j)
              unfold Instance.bid at ht
              have hvs : 0 ≤ vmax j := by rw [hstar j]; exact hv _ _
              have hv' : (1 - β) * vmax j ≤ κ * I.val w j := by
                rw [hstar j]
                have hk := hκ w (istar j)
                have hmi := (hm (istar j)).1
                have h2 : (1 - β) * (m (istar j) * I.val (istar j) j)
                    ≤ κ * m (istar j) * I.val w j :=
                  le_trans ht (mul_le_mul_of_nonneg_right hk (hv w j))
                have h3 : m (istar j) * ((1 - β) * I.val (istar j) j)
                    ≤ m (istar j) * (κ * I.val w j) := by
                  linarith
                exact le_of_mul_le_mul_left h3 (by linarith)
              nlinarith [(hx w j).1]
            · rw [← h0]; simp
  -- global accounting
  have hwel : I.welfare x = ∑ j, (A j + B j) := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hsplitV j
  have hrev : (1 - β) * ∑ w, ∑ j, x w j * I.highestOther m w j ≤ I.welfare x := by
    unfold Instance.welfare
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => hros w
  have hPsum : (1 - β) * ∑ j, P j ≤ I.welfare x := by
    have h1 : ∑ j, P j ≤ ∑ w, ∑ j, x w j * I.highestOther m w j :=
      calc ∑ j, P j ≤ ∑ j, ∑ w, x w j * I.highestOther m w j := Finset.sum_le_sum fun j _ => hPle j
        _ = ∑ w, ∑ j, x w j * I.highestOther m w j := Finset.sum_comm
    nlinarith
  have hOPT : I.welfare y ≤ ∑ j, A j + ∑ j, P j := by
    calc I.welfare y ≤ ∑ j, vmax j := hopt
      _ ≤ ∑ j, (A j + P j) := Finset.sum_le_sum fun j _ => hitem j
      _ = ∑ j, A j + ∑ j, P j := Finset.sum_add_distrib
  have hwel' : I.welfare x = ∑ j, A j + ∑ j, B j := by rw [hwel, Finset.sum_add_distrib]
  have hOPT2 : (1 - β) * I.welfare y ≤ (1 - β) * ∑ j, A j + κ * ∑ j, B j := by
    calc (1 - β) * I.welfare y ≤ (1 - β) * ∑ j, vmax j := mul_le_mul_of_nonneg_left hopt h1β
      _ = ∑ j, (1 - β) * vmax j := Finset.mul_sum _ _ _
      _ ≤ ∑ j, ((1 - β) * A j + κ * B j) := Finset.sum_le_sum fun j _ => hitem2 j
      _ = (1 - β) * ∑ j, A j + κ * ∑ j, B j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hho0' : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0' i j)
  have hPrev : ∑ j, P j ≤ I.revenue m x := by
    unfold Instance.revenue
    simp only [hprice]
    calc ∑ j, P j ≤ ∑ j, ∑ w, x w j * I.highestOther m w j := Finset.sum_le_sum fun j _ => hPle j
      _ = ∑ w, ∑ j, x w j * I.highestOther m w j := Finset.sum_comm
  have hM1 : 1 ≤ κ := by
    have h := hκ (Classical.arbitrary N) (Classical.arbitrary N)
    have hm1 := (hm (Classical.arbitrary N)).1
    nlinarith
  have l1 : I.welfare y - I.welfare x ≤ I.revenue m x - ∑ j, B j := by linarith
  have l2 : (1 - β) * (I.welfare y - I.welfare x) ≤ (κ - 1 + β) * ∑ j, B j := by
    rw [hwel']; linarith
  have hc : 0 ≤ κ - 1 + β := by linarith
  have k1 := mul_le_mul_of_nonneg_left l1 hc
  nlinarith [k1, l2]
