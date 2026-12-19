-- Prove2me | solution 1 for AutobidInapprox.edge_item_welfare_sum_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:54:57.100058+00:00
-- url     : https://prove2.me/submissions/54bec764-da0f-4254-adf4-e7f3dfd24920

import Mathlib
import Theorems.hex_4c.hex_47.Thm_AutobidInapprox_edge_item_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S L E : Type} [Fintype N] [Fintype S] [Fintype E]
    (I : Instance N S) (ε β : ℝ) (edgeB incB : E → N) (c : E → L → N)
    (edgeItem incItem : E → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (hε : 0 < ε) (hβ : β * (1 + ε) < ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    ∑ e, ∑ i, x i (edgeItem e) * I.val i (edgeItem e) = (1 + ε) * Fintype.card E := by
  have hper : ∀ e, ∑ i, x i (edgeItem e) * I.val i (edgeItem e) = 1 + ε := by
    intro e
    obtain ⟨h1, h0⟩ := edge_item_approx I ε β (edgeB e) (incB e) (c e) (edgeItem e) (incItem e)
      (hG e) hε hβ m x h
    rw [Finset.sum_eq_single (edgeB e)]
    · rw [h1, (hG e).val_edge_edge, one_mul]
    · intro i _ hi
      rw [h0 i hi, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [Finset.sum_congr rfl (fun e _ => hper e), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm]
