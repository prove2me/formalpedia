-- Prove2me | solution 1 for MetricTSPSublinear.lemma_5_5_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:48.284123+00:00
-- url     : https://prove2.me/submissions/d374ca8d-3267-43fb-a52d-a80021a41692

import Mathlib

theorem solution {Seg ι : Type} [Fintype Seg] [DecidableEq Seg] [DecidableEq ι]
    (w : Seg → ℝ) (hw : ∀ s, 0 ≤ w s) (I : Finset ι) (P : ι → Finset Seg)
    (hcover : ∀ s, ∃ e ∈ I, s ∈ P e) :
    ∑ s ∈ Finset.univ.filter (fun s => 2 ≤ (I.filter (fun e => s ∈ P e)).card), w s ≤
      ∑ e ∈ I, ∑ s ∈ P e, w s - ∑ s, w s := by
  set m : Seg → ℕ := fun s => (I.filter (fun e => s ∈ P e)).card with hm
  have hdouble : ∑ e ∈ I, ∑ s ∈ P e, w s = ∑ s, (m s : ℝ) * w s := by
    calc ∑ e ∈ I, ∑ s ∈ P e, w s = ∑ e ∈ I, ∑ s, if s ∈ P e then w s else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ s, ∑ e ∈ I, if s ∈ P e then w s else 0 := Finset.sum_comm
      _ = ∑ s, (m s : ℝ) * w s := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hm1 : ∀ s, 1 ≤ m s := by
    intro s
    obtain ⟨e, he, hs⟩ := hcover s
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hs⟩⟩
  have hpt : ∀ s, w s + (if 2 ≤ m s then w s else 0) ≤ (m s : ℝ) * w s := by
    intro s
    split_ifs with h
    · have : (2 : ℝ) ≤ m s := by exact_mod_cast h
      nlinarith [hw s]
    · have : (1 : ℝ) ≤ m s := by exact_mod_cast hm1 s
      nlinarith [hw s]
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hpt s)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  rw [hdouble]
  linarith
