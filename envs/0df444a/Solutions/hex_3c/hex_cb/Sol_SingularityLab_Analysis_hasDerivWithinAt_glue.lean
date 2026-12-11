-- Prove2me | solution 1 for SingularityLab.Analysis.hasDerivWithinAt_glue
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:18:25.201128+00:00
-- url     : https://prove2.me/submissions/87c58367-934e-42c7-912d-6906cbb1f0c8

import Mathlib


section




namespace SingularityLab.Analysis

open Set Metric NNReal Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Gluing two solutions on adjacent closed intervals. -/
private theorem __p2m_sourceProof_a359fd2c2ac24bee {f : ℝ → F → F} {α β : ℝ → F} {p c q : ℝ} (hpc : p ≤ c)
    (hcq : c ≤ q)
    (hα : ∀ t ∈ Icc p c, HasDerivWithinAt α (f t (α t)) (Icc p c) t)
    (hβ : ∀ t ∈ Icc c q, HasDerivWithinAt β (f t (β t)) (Icc c q) t) (hαβ : α c = β c) :
    ∀ t ∈ Icc p q, HasDerivWithinAt (fun s => if s ≤ c then α s else β s)
      (f t (if t ≤ c then α t else β t)) (Icc p q) t := by
  intro t ht
  rw [← Icc_union_Icc_eq_Icc hpc hcq]
  apply HasDerivWithinAt.union
  · by_cases h : t ∈ Icc p c
    · have hγ : (if t ≤ c then α t else β t) = α t := by simp [h.2]
      rw [hγ]
      exact (hα t h).congr (fun s hs => by simp [hs.2]) (by simp [h.2])
    · have : t ∉ closure (Icc p c) := by rwa [closure_Icc]
      exact HasFDerivWithinAt.of_notMem_closure this
  · by_cases h : t ∈ Icc c q
    · have hγ : (if t ≤ c then α t else β t) = β t := by
        by_cases htc : t ≤ c
        · have : t = c := le_antisymm htc h.1
          simp [this, hαβ]
        · simp [htc]
      rw [hγ]
      refine (hβ t h).congr (fun s hs => ?_) (by simpa using hγ)
      by_cases hsc : s ≤ c
      · have : s = c := le_antisymm hsc hs.1
        simp [this, hαβ]
      · simp [hsc]
    · have : t ∉ closure (Icc c q) := by rwa [closure_Icc]
      exact HasFDerivWithinAt.of_notMem_closure this

variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}











end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_a359fd2c2ac24bee) := @SingularityLab.Analysis.__p2m_sourceProof_a359fd2c2ac24bee
