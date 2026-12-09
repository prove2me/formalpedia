-- Prove2me | solution 1 for Noba2021.Bridges.strictPassageContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:52:07.65892+00:00
-- url     : https://prove2.me/submissions/de335e7d-43d6-498a-ae1a-7bc2ff786b85

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ)
    (hR : ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) :
    (∀ s : ℝ≥0, 0 < s → (s:WithTop ℝ≥0) < firstAbove Y a ω → Y s ω ≤ a) ∧
    (∀ t : ℝ≥0, firstAbove Y a ω = (t:WithTop ℝ≥0) → a ≤ Y t ω) := by
  constructor
  · intro s hs hp
    by_contra! h
    exact hp.not_ge (sInf_le (show (s:WithTop ℝ≥0) ∈
      {t | ∃ u : ℝ≥0, 0 < u ∧ a < Y u ω ∧ t = (u:WithTop ℝ≥0)} from ⟨s,hs,h,rfl⟩))
  · intro t ht
    by_contra! h
    have H : ∀ᶠ s in 𝓝[Ici t] t, Y s ω < a := (hR t).tendsto.eventually (gt_mem_nhds h)
    obtain ⟨ε,hε,hh⟩ := Metric.mem_nhdsWithin_iff.mp H
    let r : ℝ≥0 := t + Real.toNNReal ε
    have hr : t < r := lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hε)
    have hR' : (r:WithTop ℝ≥0) ≤ firstAbove Y a ω := by
      apply le_sInf
      rintro s ⟨u,hu,hu',rfl⟩
      by_contra! hu''
      have hur : u < r := by exact_mod_cast hu''
      have hut : t ≤ u := by
        by_contra! h'
        have H' := sInf_le (show (u:WithTop ℝ≥0) ∈
          {p | ∃ v : ℝ≥0, 0 < v ∧ a < Y v ω ∧ p = (v:WithTop ℝ≥0)} from ⟨u,hu,hu',rfl⟩)
        rw [← show firstAbove Y a ω = sInf {p : WithTop ℝ≥0 |
          ∃ v : ℝ≥0, 0 < v ∧ a < Y v ω ∧ p = (v:WithTop ℝ≥0)} from rfl,ht] at H'
        exact (not_le_of_gt h') (by exact_mod_cast H')
      have hdist : dist u t < ε := by
        rw [NNReal.dist_eq,abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr (show (t:ℝ) ≤ (u:ℝ) from by exact_mod_cast hut))]
        have hrr : (u:ℝ) < (r:ℝ) := by exact_mod_cast hur
        simp only [r,NNReal.coe_add,Real.coe_toNNReal _ hε.le] at hrr
        linarith
      exact hu'.not_ge (hh ⟨hdist,hut⟩).le
    rw [ht] at hR'
    exact hr.not_ge (by exact_mod_cast hR')
