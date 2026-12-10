-- Prove2me | solution 1 for Lee2026.corrRatio_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:28:34.566848+00:00
-- url     : https://prove2.me/submissions/08177533-4e90-4b4d-9a0d-53472e92cb82

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} {y w p : F} (hy : y ∈ K)
    (hp : IsNearest K w p) : corrRatio y w p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  exact div_le_one_of_le₀ (hp.2 y hy) (norm_nonneg _)


