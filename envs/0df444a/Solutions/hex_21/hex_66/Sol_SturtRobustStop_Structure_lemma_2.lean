-- Prove2me | solution 1 for SturtRobustStop.Structure.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:53:35.664693+00:00
-- url     : https://prove2.me/submissions/214c7117-0186-4795-be13-1cf6c56c96d9

import Definitions.hex_93.hex_27.Def_SturtRobustStop_Structure_Pruning

open scoped ENNReal
open SturtRobustStop.Structure

theorem p3_firstIndex_eq {T : ℕ} (p : Fin T → Prop) (t : Fin T) (ht : p t)
    (hlt : ∀ s, s < t → ¬ p s) : firstIndex p = some t := by
  classical
  have hne : (Finset.univ.filter p).Nonempty := ⟨t, by simp [ht]⟩
  unfold firstIndex
  simp only [dif_pos hne]
  congr 1
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp [ht])
  · apply Finset.le_min'
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    by_contra h
    exact hlt s (lt_of_not_ge h) hs

theorem p3_firstIndex_some {T : ℕ} (p : Fin T → Prop) (t : Fin T) (ht : p t) :
    ∃ s, firstIndex p = some s ∧ s ≤ t ∧ p s := by
  classical
  have hne : (Finset.univ.filter p).Nonempty := ⟨t, by simp [ht]⟩
  refine ⟨(Finset.univ.filter p).min' hne, ?_, ?_, ?_⟩
  · unfold firstIndex; simp only [dif_pos hne]
  · exact Finset.min'_le _ _ (by simp [ht])
  · have := Finset.min'_mem _ hne
    simpa using this

theorem solution {T N d : ℕ} (D : Model T N d) (μ : Policy T (State d))
    (hμ : TerminalFeasible D μ) :
    ∀ i : Fin N, IsLeast (reachableRewards D μ hμ i) (sampleReward D μ i) := by
  classical
  intro i
  set ts := canonicalAssignment D μ hμ i with hts_def
  have hts : box D i ts ⊆ μ.stop ts := by
    have := Finset.min'_mem _ (guaranteedTimes_nonempty D μ hμ i)
    simp only [guaranteedTimes, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hmin : ∀ s, box D i s ⊆ μ.stop s → ts ≤ s := fun s hs =>
    Finset.min'_le _ _ (by simp [guaranteedTimes, hs])
  have hA : ∀ y ∈ uncertainty D i, ∃ t, stoppingTime μ y = some t ∧ t ≤ ts ∧
      y t ∈ μ.stop t := by
    intro y hy
    exact p3_firstIndex_some (fun t => y t ∈ μ.stop t) ts (hts (hy ts))
  have hcenter : ∀ s, D.sample i s ∈ box D i s := fun s => center_mem_uncertainty D i s
  constructor
  · -- membership
    let f : {y // y ∈ uncertainty D i} → ℝ≥0∞ :=
      fun y => (D.payoff (stoppingTime μ y.val) (D.sample i) : ℝ≥0∞)
    have hfin : (Set.range f).Finite := by
      apply (Set.finite_range (fun t : Fin T => (D.reward t (D.sample i) : ℝ≥0∞))).subset
      rintro _ ⟨y, rfl⟩
      obtain ⟨t, ht, _, _⟩ := hA y.val y.property
      exact ⟨t, by simp [f, ht, Model.payoff]⟩
    have hne : (Set.range f).Nonempty := ⟨_, ⟨⟨D.sample i, center_mem_uncertainty D i⟩, rfl⟩⟩
    have hmem := hne.csInf_mem hfin
    obtain ⟨y0, hy0⟩ := hmem
    have hsr : sampleReward D μ i = f y0 := by
      rw [hy0]; rfl
    obtain ⟨t, ht, htle, hst⟩ := hA y0.val y0.property
    refine ⟨t, htle, ⟨y0.val t, y0.property t, hst⟩, ?_⟩
    rw [hsr]; simp [f, ht, Model.payoff]
  · -- lower bound
    rintro r ⟨t, htle, ⟨z, hzb, hzs⟩, rfl⟩
    have hex : ∀ s, s < t → ∃ w ∈ box D i s, w ∉ μ.stop s := by
      intro s hs
      by_contra h
      push Not at h
      have := hmin s h
      exact absurd (lt_of_lt_of_le hs htle) (not_lt.mpr this)
    let y : SturtRobustStop.Structure.Path T d := fun s =>
      if h : s < t then Classical.choose (hex s h) else if s = t then z else D.sample i s
    have hyU : y ∈ uncertainty D i := by
      intro s
      simp only [y]
      split_ifs with h1 h2
      · exact (Classical.choose_spec (hex s h1)).1
      · subst h2; exact hzb
      · exact hcenter s
    have hyt : y t = z := by simp [y]
    have hτ : stoppingTime μ y = some t := by
      apply p3_firstIndex_eq
      · show y t ∈ μ.stop t
        rw [hyt]; exact hzs
      · intro s hs
        show ¬ y s ∈ μ.stop s
        simp only [y, dif_pos hs]
        exact (Classical.choose_spec (hex s hs)).2
    have := iInf_le (fun y : {y // y ∈ uncertainty D i} =>
      (D.payoff (stoppingTime μ y.val) (D.sample i) : ℝ≥0∞)) ⟨y, hyU⟩
    simpa [sampleReward, hτ, Model.payoff] using this
