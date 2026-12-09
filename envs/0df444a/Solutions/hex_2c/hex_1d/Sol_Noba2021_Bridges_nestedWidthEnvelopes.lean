-- Prove2me | solution 1 for Noba2021.Bridges.nestedWidthEnvelopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:48:05.74969+00:00
-- url     : https://prove2.me/submissions/ae623374-e38a-4127-8f08-5311903c853d

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (w : ℝ) (hw : 0 < w) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 w)) (hpos : ∀ n, w/2 ≤ s n) :
    ∃ a b : ℕ → ℝ, Monotone a ∧ Antitone b ∧
      (∀ n, w/2 ≤ a n ∧ a n ≤ w ∧ a n ≤ s n ∧ w ≤ b n ∧ s n ≤ b n) ∧
      Tendsto (fun n => b n-a n) atTop (𝓝 0) := by
  let r (n : ℕ) := |s n-w|
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,sub_self,abs_zero] using (hs.sub (tendsto_const_nhds (x := w))).abs
  let d (n : ℕ) := sSup (r '' Ici n)
  have he (n : ℕ) : (r '' Ici n).Nonempty := ⟨r n,mem_image_of_mem _ (mem_Ici.mpr le_rfl)⟩
  have hb (n : ℕ) : BddAbove (r '' Ici n) := by
    have H : r '' Ici n ⊆ range r := by
      rintro y ⟨m,_,rfl⟩
      exact mem_range_self m
    exact (Metric.isBounded_range_of_tendsto r hr).bddAbove.mono H
  have hd (n : ℕ) : r n ≤ d n := le_csSup (hb n) (mem_image_of_mem _ (mem_Ici.mpr le_rfl))
  have hm : Antitone d := by
    intro n m hnm
    exact csSup_le (he m) (fun _ hy => le_csSup (hb n)
      (image_mono (Ici_subset_Ici.mpr hnm) hy))
  have hdt : Tendsto d atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨N,?_⟩
    intro n hn
    have hu : d n ≤ ε/2 := by
      apply csSup_le (he n)
      rintro v ⟨m,hm,e⟩
      rw [← e]
      exact (hN m (hn.trans (mem_Ici.mp hm))).le
    have hl := (abs_nonneg (s n-w)).trans (hd n)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hl]
    linarith
  let a (n : ℕ) := max (w/2) (w-d n)
  let b (n : ℕ) := w+d n
  have ha0 (n : ℕ) : 0 ≤ d n := (abs_nonneg (s n-w)).trans (hd n)
  have hAt : Tendsto a atTop (𝓝 w) := by
    simpa only [a,sub_zero,max_eq_right (show w/2 ≤ w by linarith)] using
      (tendsto_const_nhds (x := w/2)).max ((tendsto_const_nhds (x := w)).sub hdt)
  have hBt : Tendsto b atTop (𝓝 w) := by
    simpa only [b,add_zero] using (tendsto_const_nhds (x := w)).add hdt
  refine ⟨a,b,?_,?_,?_,by simpa only [sub_self] using hBt.sub hAt⟩
  · intro n m hnm
    exact max_le_max le_rfl (sub_le_sub_left (hm hnm) _)
  · intro n m hnm
    exact add_le_add_right (hm hnm) w
  · intro n
    refine ⟨le_max_left _ _,max_le (by linarith) (sub_le_self _ (ha0 n)),
      max_le (hpos n) ?_,le_add_of_nonneg_right (ha0 n),?_⟩
    · have h := (neg_abs_le (s n-w)).trans' (neg_le_neg (hd n))
      linarith
    · have h := (le_abs_self (s n-w)).trans (hd n)
      linarith
