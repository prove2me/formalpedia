-- Prove2me | solution 1 for LefebvreVariations.kneser_poulsen_line
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:33:59.774959+00:00
-- url     : https://prove2.me/submissions/55b5866b-2c7d-4472-b05a-3a04372da8d4

import Mathlib


open MeasureTheory Set

theorem kp_line_real_finset {n : ℕ} (x x' r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∀ i j, |x' i - x' j| ≤ |x i - x j|) (s : Finset (Fin n)) :
    volume (⋃ i ∈ s, Metric.ball (x' i) (r i)) ≤ volume (⋃ i ∈ s, Metric.ball (x i) (r i)) := by
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hsplit : ∃ y, y ∉ (⋃ i ∈ s, Metric.ball (x i) (r i)) ∧
      (∃ i ∈ s, x i < y) ∧ (∃ j ∈ s, y < x j)
  · obtain ⟨y, hy, ⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩ := hsplit
    simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists, not_lt] at hy
    set A := s.filter (fun k => x k < y)
    set B := s.filter (fun k => y < x k)
    have hA : A ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : j ∈ A := h ▸ hj
      simp [A] at this; linarith [this.2]
    have hB : B ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : i ∈ B := h ▸ hi
      simp [B] at this; linarith [this.2]
    have hne : ∀ k ∈ s, x k < y ∨ y < x k := by
      intro k hk
      rcases lt_trichotomy (x k) y with h | h | h
      · exact Or.inl h
      · have := hy k hk; rw [h, sub_self, abs_zero] at this; linarith [hr k]
      · exact Or.inr h
    have hsplitU : ∀ z : Fin n → ℝ, (⋃ k ∈ s, Metric.ball (z k) (r k)) =
        (⋃ k ∈ A, Metric.ball (z k) (r k)) ∪ (⋃ k ∈ B, Metric.ball (z k) (r k)) := by
      intro z
      ext w
      simp only [mem_iUnion, mem_union, exists_prop, A, B, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, hw⟩
        rcases hne k hk with h | h
        · exact Or.inl ⟨k, ⟨hk, h⟩, hw⟩
        · exact Or.inr ⟨k, ⟨hk, h⟩, hw⟩
      · rintro (⟨k, ⟨hk, _⟩, hw⟩ | ⟨k, ⟨hk, _⟩, hw⟩) <;> exact ⟨k, hk, hw⟩
    have hdisj : Disjoint (⋃ k ∈ A, Metric.ball (x k) (r k))
        (⋃ k ∈ B, Metric.ball (x k) (r k)) := by
      rw [Set.disjoint_left]
      intro w hwA hwB
      simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop, A, B,
        Finset.mem_filter] at hwA hwB
      obtain ⟨k, ⟨hk, hk'⟩, hw⟩ := hwA
      obtain ⟨l, ⟨hl, hl'⟩, hw'⟩ := hwB
      have h1 := hy k hk
      have h2 := hy l hl
      rw [abs_of_pos (by linarith)] at h1
      rw [abs_sub_comm, abs_of_pos (by linarith)] at h2
      rw [abs_lt] at hw hw'
      linarith [hw.2, hw'.1]
    have hmeas : MeasurableSet (⋃ k ∈ B, Metric.ball (x k) (r k)) :=
      Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_ball)
    rw [hsplitU x', hsplitU x, measure_union hdisj hmeas]
    exact (measure_union_le _ _).trans (add_le_add (ih A hA) (ih B hB))
  · push Not at hsplit
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    obtain ⟨a, ha, hamax⟩ := s.exists_max_image (fun k => x k + r k) hs
    obtain ⟨b, hb, hbmin⟩ := s.exists_min_image (fun k => x k - r k) hs
    obtain ⟨a', ha', ha'max⟩ := s.exists_max_image (fun k => x' k + r k) hs
    obtain ⟨b', hb', hb'min⟩ := s.exists_min_image (fun k => x' k - r k) hs
    have hsub : Ioo (x b - r b) (x a + r a) ⊆ ⋃ i ∈ s, Metric.ball (x i) (r i) := by
      intro y hy
      by_contra hny
      have hball : ∀ k ∈ s, |y - x k| ≥ r k := by
        intro k hk
        by_contra hlt
        push Not at hlt
        exact hny (mem_biUnion hk (by rw [Metric.mem_ball, Real.dist_eq]; exact hlt))
      have hb1 := hball b hb
      have ha1 := hball a ha
      rcases lt_trichotomy (x b) y with h | h | h
      · have hall := hsplit y hny ⟨b, hb, h⟩ a ha
        have : |y - x a| = y - x a := abs_of_nonneg (by linarith)
        rw [this] at ha1
        linarith [hy.2]
      · rw [h, sub_self, abs_zero] at hb1; linarith [hr b]
      · have : |y - x b| = x b - y := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
        rw [this] at hb1
        linarith [hy.1]
    have hsup : (⋃ i ∈ s, Metric.ball (x' i) (r i)) ⊆ Ioo (x' b' - r b') (x' a' + r a') := by
      intro y hy
      simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop] at hy
      obtain ⟨k, hk, hyk⟩ := hy
      rw [abs_lt] at hyk
      exact ⟨by linarith [hb'min k hk], by linarith [ha'max k hk]⟩
    refine (measure_mono hsup).trans (le_trans ?_ (measure_mono hsub))
    rw [Real.volume_Ioo, Real.volume_Ioo]
    apply ENNReal.ofReal_le_ofReal
    have hd := hc a' b'
    have e1 := hamax a' ha'
    have e2 := hamax b' hb'
    have e3 := hbmin a' ha'
    have e4 := hbmin b' hb'
    have h1 := le_abs_self (x' a' - x' b')
    rcases le_total (x b') (x a') with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)] at hd; linarith
    · rw [abs_of_nonpos (sub_nonpos.2 h)] at hd; linarith

theorem solution (n : ℕ)
    (centers : Fin n → EuclideanSpace ℝ (Fin 1))
    (centers' : Fin n → EuclideanSpace ℝ (Fin 1))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hcontract : ∀ i j : Fin n, dist (centers' i) (centers' j) ≤ dist (centers i) (centers j)) :
    MeasureTheory.volume (⋃ i, Metric.ball (centers' i) (r i)) ≤
    MeasureTheory.volume (⋃ i, Metric.ball (centers i) (r i)) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  have hdist : ∀ p q : EuclideanSpace ℝ (Fin 1), dist p q = |e p - e q| := by
    intro p q
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq, abs_abs]
    rfl
  have hpre : ∀ z : Fin n → EuclideanSpace ℝ (Fin 1),
      (⋃ i, Metric.ball (z i) (r i)) = e ⁻¹' (⋃ i ∈ (Finset.univ : Finset (Fin n)),
        Metric.ball (e (z i)) (r i)) := by
    intro z
    ext p
    simp only [mem_iUnion, Metric.mem_ball, mem_preimage, Finset.mem_univ, exists_const,
      Real.dist_eq, hdist]
  rw [hpre centers', hpre centers, he.measure_preimage_equiv, he.measure_preimage_equiv]
  exact kp_line_real_finset (fun i => e (centers i)) (fun i => e (centers' i)) r hr
    (fun i j => by rw [← hdist, ← hdist]; exact hcontract i j) _
