-- Prove2me | solution 1 for WhitneyEmbedding.residual_compl_iUnion_image_of_finrank_lt
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:47:57.115923+00:00
-- url     : https://prove2.me/submissions/6ebf937e-5dc4-4537-9425-dfa8a93d683b

import Mathlib
open Function Filter Module Set Topology

theorem solution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : finrank ℝ E < finrank ℝ F)
    (f : ℕ → E → F) (U K : ℕ → Set E)
    (hU : ∀ i, Convex ℝ (U i)) (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i)) :
    ∀ᶠ y in residual F, ∀ i, y ∉ f i '' K i := by
  rw [eventually_countable_forall]
  intro i
  have hcpt : IsCompact (f i '' K i) :=
    (hK i).image_of_continuousOn ((hf i).continuousOn.mono (hKU i))
  have hdimK : dimH (K i) < finrank ℝ F := by
    calc dimH (K i) ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
      _ = finrank ℝ E := Real.dimH_of_nonempty_interior (by simp)
      _ < finrank ℝ F := by exact_mod_cast hdim
  have hdense : Dense (f i '' K i)ᶜ :=
    (hf i).dense_compl_image_of_dimH_lt_finrank (hU i) (hKU i) hdimK
  exact residual_of_dense_open hcpt.isClosed.isOpen_compl hdense
