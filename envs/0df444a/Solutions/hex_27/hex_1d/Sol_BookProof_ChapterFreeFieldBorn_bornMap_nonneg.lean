-- Prove2me | solution 1 for BookProof.ChapterFreeFieldBorn.bornMap_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-05T16:49:16.474034+00:00
-- url     : https://prove2.me/submissions/e0741055-83c1-4f0f-ab73-44b05b17c18c

import Mathlib
import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn

set_option autoImplicit false

open BookProof.ChapterFreeFieldBorn MeasureTheory BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere BookProof.ChapterFreeFieldSphereSupport in
theorem solution {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) : 0 ≤ bornMap x k := by
  unfold bornMap
  exact sq_nonneg _
