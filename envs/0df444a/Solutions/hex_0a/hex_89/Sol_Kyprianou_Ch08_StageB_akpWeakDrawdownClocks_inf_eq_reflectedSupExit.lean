-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.akpWeakDrawdownClocks_inf_eq_reflectedSupExit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:49:29.044033+00:00
-- url     : https://prove2.me/submissions/6eea2939-32d9-4ff5-a629-fcb2ab7dfc34

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_e7.hex_2c.Def_Avram2004_Exit_reflected

open Set
open scoped NNReal

open Kyprianou.Ch08

/-- The Chapter 8 strict drawdown clock is the infimum of AKP's weak clocks
    over any countable set of thresholds strictly above the barrier and cofinal
    at it from the right. In particular the thresholds need not be monotone. -/
theorem solution
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x a : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hzero : X 0 ω = 0)
    (hbounded : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω})
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n)
    (hnear : ∀ b : ℝ, 0 < b → ∃ n, e n < b) :
    (⨅ n : ℕ, Avram2004.Exit.tau x 0 X (a + e n) ω) = reflectedSupExit X x a ω := by
  have hrefl (t : ℝ≥0) : Avram2004.Exit.refl x 0 X t ω = reflectAtSup X x t ω := by
    unfold Avram2004.Exit.refl Avram2004.Exit.runMax reflectAtSup runningSup
    simp only [zero_add]
    have heq : (fun u => X u ω) '' Icc (0 : ℝ≥0) t =
        {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω} := by
      ext y
      constructor
      · rintro ⟨u, ⟨_, hut⟩, rfl⟩
        exact ⟨u, hut, rfl⟩
      · rintro ⟨u, hut, rfl⟩
        exact ⟨u, ⟨zero_le, hut⟩, rfl⟩
    rw [heq]
  have hnonneg (t : ℝ≥0) : 0 ≤ reflectAtSup X x t ω := by
    apply sub_nonneg.mpr
    exact (le_csSup (hbounded t) ⟨t, le_rfl, rfl⟩).trans (le_max_right _ _)
  have hstart : reflectAtSup X x 0 ω = x := by
    have heq : {y : ℝ | ∃ u : ℝ≥0, u ≤ 0 ∧ y = X u ω} = {0} := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hz : u = 0 := le_antisymm hu zero_le
        simp [hz, hzero]
      · intro hy
        exact ⟨0, le_rfl, by simpa [hzero] using hy⟩
    rw [reflectAtSup, runningSup, heq]
    simp [hzero, max_eq_left hx]
  unfold Avram2004.Exit.tau reflectedSupExit tauPlus
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, _, rfl, ht⟩
    obtain ⟨n, hn⟩ := hnear (reflectAtSup X x t ω - a) (sub_pos.mpr ht)
    have hm : t ∈ {t : ℝ≥0 | Avram2004.Exit.refl x 0 X t ω ∉ Ico 0 (a + e n)} := by
      simp only [mem_ofPred_eq, hrefl, mem_Ico, hnonneg, true_and, not_lt]
      linarith
    exact iInf_le_of_le n (iInf_le_of_le t (iInf_le _ hm))
  · refine le_iInf fun n => le_iInf fun t => le_iInf fun ht => ?_
    have hbound : a + e n ≤ reflectAtSup X x t ω := by
      simpa only [Set.mem_ofPred_eq, hrefl, mem_Ico, hnonneg, true_and, not_lt] using ht
    have habove : a < reflectAtSup X x t ω := (lt_add_of_pos_right a (he n)).trans_le hbound
    have hpos : 0 < t := by
      refine lt_of_le_of_ne zero_le (Ne.symm ?_)
      intro hz
      subst t
      rw [hstart] at habove
      exact habove.not_ge hxa
    exact sInf_le ⟨t, hpos, rfl, habove⟩


