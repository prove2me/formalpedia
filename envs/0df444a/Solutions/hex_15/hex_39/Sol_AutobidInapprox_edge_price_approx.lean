-- Prove2me | solution 1 for AutobidInapprox.edge_price_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:02:36.864618+00:00
-- url     : https://prove2.me/submissions/102bdc9f-93a9-45d8-bd6c-e6dd10a12daf

import Mathlib
import Theorems.hex_4c.hex_47.Thm_AutobidInapprox_edge_item_approx

open AutobidInapprox in
theorem solution {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β δ : ℝ)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hβ : β * (1 + ε) < ε) (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    x edgeB edgeItem * I.highestOther m edgeB edgeItem ≤ 1 ∧
      ((∃ σ, (1 - β) * I.M ≤ m (c σ)) →
        1 - β ≤ x edgeB edgeItem * I.highestOther m edgeB edgeItem) ∧
      ((∀ σ, m (c σ) ≤ 1 + δ) →
        x edgeB edgeItem * I.highestOther m edgeB edgeItem ≤ (1 + δ) / I.M) := by
  classical
  have hx := (edge_item_approx I ε β edgeB incB c edgeItem incItem hG hε hβ m x h).1
  rw [hx, one_mul]
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hM1 : 1 ≤ I.M := le_trans (h.1 edgeB).1 (h.1 edgeB).2
  have hMpos : 0 < I.M := by linarith
  -- bids of the competitors on the edge item
  have bidc : ∀ σ, I.bid m (c σ) edgeItem = m (c σ) / I.M := by
    intro σ; rw [bid, hG.val_c_edge, mul_one_div]
  have bido : ∀ i, i ≠ edgeB → (∀ σ, i ≠ c σ) → I.bid m i edgeItem = 0 := by
    intro i h1 h2; rw [bid, hG.val_other_edge i h1 h2, mul_zero]
  have upper : ∀ b : ℝ, 0 ≤ b → (∀ σ, m (c σ) / I.M ≤ b) →
      I.highestOther m edgeB edgeItem ≤ b := by
    intro b hb hc
    unfold Instance.highestOther
    refine (Finset.fold_max_le _).2 ⟨hb, ?_⟩
    intro i hi
    have hie : i ≠ edgeB := Finset.ne_of_mem_erase hi
    by_cases hc' : ∃ σ, i = c σ
    · obtain ⟨σ, rfl⟩ := hc'
      rw [bidc]; exact hc σ
    · push Not at hc'
      rw [bido i hie hc']; exact hb
  have lower : ∀ σ, m (c σ) / I.M ≤ I.highestOther m edgeB edgeItem := by
    intro σ
    rw [← bidc]
    unfold Instance.highestOther
    exact (Finset.le_fold_max _).2
      (Or.inr ⟨c σ, Finset.mem_erase.2 ⟨hG.edge_ne_c σ, Finset.mem_univ _⟩, le_rfl⟩)
  refine ⟨upper 1 zero_le_one (fun σ => ?_), fun ⟨σ, hσ⟩ => ?_, fun hall => ?_⟩
  · rw [div_le_one hMpos]; exact (h.1 (c σ)).2
  · refine le_trans ?_ (lower σ)
    rw [le_div_iff₀ hMpos]; exact hσ
  · exact upper _ (div_nonneg (by linarith) hMpos.le)
      (fun σ => div_le_div_of_nonneg_right (hall σ) hMpos.le)
