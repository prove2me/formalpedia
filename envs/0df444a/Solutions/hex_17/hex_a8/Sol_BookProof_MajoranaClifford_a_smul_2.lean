-- Prove2me | solution 2 for BookProof.MajoranaClifford.a_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:53.169694+00:00
-- url     : https://prove2.me/submissions/b02d1679-7bde-4210-b612-cab82198d55b

-- Generated from ChapterMajoranaClifford.lean — theorem BookProof.MajoranaClifford.a_smul
import Mathlib
import Definitions.hex_96.hex_45.Def_ChapterMajoranaClifford
open BookProof.MajoranaClifford









open RealInnerProductSpace CliffordAlgebra QuadraticMap


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem solution (c : ℝ) (v : V) : a (c • v) = c • a v := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
