-- Prove2me | solution 3 for BookProof.ChapterA3.castMat_minkowskiMatZ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:08.534146+00:00
-- url     : https://prove2.me/submissions/899ca319-d81a-40f3-a592-819efedf0d7a

-- Generated from ChapterA3e.lean — theorem BookProof.ChapterA3.castMat_minkowskiMatZ
import Mathlib
import Definitions.hex_39.hex_8a.Def_ChapterA3e
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_c3.hex_e8.Def_ChapterA3b
import Definitions.hex_72.hex_aa.Def_ChapterA3d
open BookProof.ChapterA3


open Matrix
theorem solution :
    (Int.castRingHom ℝ).mapMatrix minkowskiMatZ = minkowskiMat := by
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
  | (try unfold Int.castRingHom; try unfold mapMatrix; try unfold minkowskiMatZ; first | rfl | ring | abel | norm_num | simp_all | grind)
