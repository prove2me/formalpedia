-- Prove2me | solution 1 for AutobidInapprox.incumbent_welfare_robust_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:11:03.737708+00:00
-- url     : https://prove2.me/submissions/7302cb53-4836-44bd-929e-dd0041dbdd58

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Theorems.hex_f4.hex_da.Thm_AutobidInapprox_incumbent_item_robust_approx
import Theorems.hex_60.hex_64.Thm_AutobidInapprox_incumbent_item_low_robust_approx

open AutobidInapprox

theorem solution {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β δ : ℝ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M) (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ)
    (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    ((∃ σ, (1 - β) * I.M ≤ m (c σ)) →
      1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M) ≤ ∑ i, x i incItem * I.val i incItem) ∧
    ((∀ σ, m (c σ) ≤ 1 + δ) →
      ∑ i, x i incItem * I.val i incItem ≤
        1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) + (1 + ε) / I.M) := by
  classical
  have hcase1 := incumbent_item_robust_approx I ε β edgeB incB c edgeItem incItem hG hε hβ m x h
  have hcase2 := incumbent_item_low_robust_approx I ε β δ edgeB incB c edgeItem incItem hG hε hβ0 hβ hM
    hδ hMδ m x h
  obtain ⟨hm, hx, htop, hsum, _, _⟩ := h
  have hMpos : 0 < I.M := by linarith
  have hβ1 : β < 1 := by nlinarith
  have hEB := hG.edge_ne_inc
  have hbidB : I.bid m incB incItem = m incB := by simp [Instance.bid, hG.val_inc_inc]
  have hothers : ∀ i, i ≠ edgeB → i ≠ incB → x i incItem = 0 := by
    intro i hiE hiB
    by_contra hne0
    have hpos : 0 < x i incItem := lt_of_le_of_ne (hx i incItem).1 (Ne.symm hne0)
    have h1 := htop i incItem hpos incB
    have h2 : I.bid m i incItem = 0 := by simp [Instance.bid, hG.val_other_inc i hiE hiB]
    rw [h2, hbidB] at h1
    have : 0 < (1 - β) * m incB := mul_pos (by linarith) (by linarith [(hm incB).1])
    linarith
  have hzw : x edgeB incItem + x incB incItem = 1 := by
    have := hsum incItem
    rw [Finset.sum_eq_add edgeB incB hEB (fun i _ hi => hothers i hi.1 hi.2) (by simp) (by simp)]
      at this
    exact this
  have hW : ∑ i, x i incItem * I.val i incItem =
      x incB incItem + x edgeB incItem * ((1 + ε) / I.M) := by
    rw [Finset.sum_eq_add edgeB incB hEB (fun i _ hi => by rw [hothers i hi.1 hi.2, zero_mul])
      (by simp) (by simp), hG.val_edge_inc, hG.val_inc_inc]
    ring
  set z := x edgeB incItem
  have hz0 : 0 ≤ z := (hx edgeB incItem).1
  have hD : 0 < 1 - β - (1 + ε) / I.M := by linarith
  refine ⟨fun ⟨σ, hσ⟩ => ?_, fun hlow => ?_⟩
  · have hb := hcase1 σ hσ
    have hzle : z ≤ (ε + 2 * β) / (1 - β - (1 + ε) / I.M) := by
      rw [le_div_iff₀ hD]; linarith
    rw [hW]
    have : 0 ≤ z * ((1 + ε) / I.M) := mul_nonneg hz0 (by positivity)
    linarith
  · have hb := hcase2 hlow
    rw [hW]
    have : z * ((1 + ε) / I.M) ≤ (1 + ε) / I.M := by
      have hz1 : z ≤ 1 := (hx edgeB incItem).2
      have := mul_le_mul_of_nonneg_right hz1 (show 0 ≤ (1 + ε) / I.M by positivity)
      linarith
    linarith
