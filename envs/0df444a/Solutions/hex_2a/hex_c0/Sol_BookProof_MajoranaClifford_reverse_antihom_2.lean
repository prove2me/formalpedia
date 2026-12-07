-- Prove2me | solution 2 for BookProof.MajoranaClifford.reverse_antihom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:43.147951+00:00
-- url     : https://prove2.me/submissions/cce8327d-851c-474b-981b-f55733182259

-- Generated from ChapterMajoranaClifford.lean — theorem BookProof.MajoranaClifford.reverse_antihom
import Mathlib
import Definitions.hex_96.hex_45.Def_ChapterMajoranaClifford
open BookProof.MajoranaClifford









open RealInnerProductSpace CliffordAlgebra QuadraticMap


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem solution (x y : CliffordAlgebra (Qform (V := V))) :
    reverse (x * y) = reverse y * reverse x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
