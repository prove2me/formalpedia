-- Prove2me | solution 1 for BookProof.ChapterFreeFieldBornSectionBij.bornMap_injOn_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-06T04:32:41.401004+00:00
-- url     : https://prove2.me/submissions/067464e0-0cf7-473f-86b2-18542c613959

import Mathlib
import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Definitions.hex_58.hex_e2.Def_ChapterFreeFieldBornSectionBij

set_option autoImplicit false

open MeasureTheory in
open BookProof.ChapterFreeFieldBornSectionBij BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere BookProof.ChapterFreeFieldSphereSupport BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj in
theorem solution {n : ℕ} :
    Set.InjOn (bornMap : EuclideanSpace ℝ (Fin n) → _) (nonnegOrthant n) := by
  intro x hx y hy hxy
  ext k
  have h := congrFun hxy k
  simp only [bornMap] at h
  exact (sq_eq_sq₀ (hx k) (hy k)).1 h
