-- Prove2me | solution 2 for BookProof.ChapterA3.castMat_minkowskiMatZ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:27.006812+00:00
-- url     : https://prove2.me/submissions/6cb34caf-0f4f-409f-b14e-19db6ad7e55a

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
