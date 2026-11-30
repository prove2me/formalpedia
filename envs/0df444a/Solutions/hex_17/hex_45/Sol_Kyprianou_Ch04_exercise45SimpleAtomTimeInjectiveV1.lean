-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45SimpleAtomTimeInjectiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:33:23.974608+00:00
-- url     : https://prove2.me/submissions/ca20d464-4671-44d5-b831-df5611fd20d9

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- Unit atoms of simple time fibres have distinct time coordinates. -/
theorem solution (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hMem : ∀ p, p ∈ F ↔ μ {p} = 1)
    (hSimple : ∀ t : ℝ, μ ({t} ×ˢ (univ : Set ℝ)) ≤ 1) :
    ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q := by
  classical
  intro p hp q hq ht
  by_contra hne
  have hu : μ ({p} ∪ {q}) = 2 := by
    rw [measure_union (by simpa using hne) (measurableSet_singleton q),
      (hMem p).mp hp,(hMem q).mp hq]
    norm_num
  have hs : {p} ∪ {q} ⊆ {p.1} ×ˢ (univ : Set ℝ) := by
    intro z hz
    rcases hz with hz | hz
    · have hz' : z = p := Set.mem_singleton_iff.mp hz
      subst z
      exact ⟨rfl,Set.mem_univ _⟩
    · have hz' : z = q := Set.mem_singleton_iff.mp hz
      subst z
      exact ⟨ht.symm,Set.mem_univ _⟩
  have hle := (measure_mono hs).trans (hSimple p.1)
  rw [hu] at hle
  norm_num at hle
