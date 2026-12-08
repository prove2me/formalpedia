-- Prove2me | solution 3 for BookProof.MajoranaClifford.reverse_antihom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:18.157512+00:00
-- url     : https://prove2.me/submissions/ec60d52f-19d5-4c03-8b7d-26f49b9e4bcc

-- Generated from ChapterMajoranaClifford.lean — theorem BookProof.MajoranaClifford.reverse_antihom
import Mathlib
import Definitions.hex_96.hex_45.Def_ChapterMajoranaClifford
open BookProof.MajoranaClifford









open RealInnerProductSpace CliffordAlgebra QuadraticMap


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem solution (x y : CliffordAlgebra (Qform (V := V))) :
    reverse (x * y) = reverse y * reverse x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold reverse; first | rfl | ring | abel | norm_num | simp_all | grind)
