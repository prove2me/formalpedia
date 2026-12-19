-- Prove2me | solution 1 for AutobidInapprox.incumbent_item_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:07:21.573628+00:00
-- url     : https://prove2.me/submissions/d8b7be7c-2520-44a6-a213-5129d332f7cc

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Theorems.hex_4c.hex_47.Thm_AutobidInapprox_edge_item_approx

open AutobidInapprox

theorem iia_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', by simpa using h, le_rfl⟩)

theorem iia_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j := by
  classical
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem solution {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε)
    (hβ : β * (1 + ε) < ε) (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (σ : L) (hσ : m (c σ) = I.M) :
    (1 - β - (1 + ε) / I.M) * x edgeB incItem ≤ ε + β := by
  classical
  have hedge := (edge_item_approx I ε β edgeB incB c edgeItem incItem hG hε hβ m x h).1
  obtain ⟨hm, hx, _, _, hros, _⟩ := h
  have hME := hm edgeB
  have hMpos : 0 < I.M := by linarith [hME.1, hME.2]
  have hβ1 : β < 1 := by nlinarith
  have hne := hG.items_ne
  -- value of the edge autobidder
  have hV : ∑ j, x edgeB j * I.val edgeB j =
      x edgeB edgeItem * (1 + ε) + x edgeB incItem * ((1 + ε) / I.M) := by
    rw [Finset.sum_eq_add edgeItem incItem hne (fun j _ hj => by
      rw [hG.val_edge_rest j hj.1 hj.2, mul_zero]) (by simp) (by simp)]
    rw [hG.val_edge_edge, hG.val_edge_inc]
  -- payment lower bound
  have hP : x edgeB edgeItem * I.highestOther m edgeB edgeItem +
      x edgeB incItem * I.highestOther m edgeB incItem ≤
      ∑ j, x edgeB j * I.highestOther m edgeB j := by
    rw [← Finset.sum_pair hne (f := fun j => x edgeB j * I.highestOther m edgeB j)]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    exact mul_nonneg (hx edgeB j).1 (iia_ho_nonneg I m edgeB j)
  have hh1 : 1 ≤ I.highestOther m edgeB edgeItem := by
    have := iia_bid_le_ho I m (hG.edge_ne_c σ) edgeItem
    simp only [Instance.bid, hG.val_c_edge, hσ] at this
    rw [mul_one_div_cancel hMpos.ne'] at this
    exact this
  have hh2 : 1 ≤ I.highestOther m edgeB incItem := by
    have := iia_bid_le_ho I m (Ne.symm hG.edge_ne_inc) incItem
    simp only [Instance.bid, hG.val_inc_inc, mul_one] at this
    linarith [(hm incB).1]
  have hR := hros edgeB
  rw [hV, hedge] at hR
  rw [hedge] at hP
  set y := x edgeB incItem with hy
  have hy0 : 0 ≤ y := (hx edgeB incItem).1
  have h1 : 1 + y ≤ ∑ j, x edgeB j * I.highestOther m edgeB j := by
    have : y * 1 ≤ y * I.highestOther m edgeB incItem := mul_le_mul_of_nonneg_left hh2 hy0
    linarith
  have h2 : (1 - β) * (1 + y) ≤ (1 - β) * ∑ j, x edgeB j * I.highestOther m edgeB j :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have e : (1 - β - (1 + ε) / I.M) * y = (1 - β) * (1 + y) - (1 + ε + y * ((1 + ε) / I.M)) + ε + β := by
    ring
  rw [e]; linarith
