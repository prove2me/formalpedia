-- Prove2me | solution 1 for BookProof.ChapterPinDoubleCover.etaZ_eq_mink
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:59:48.21657+00:00
-- url     : https://prove2.me/submissions/47ed7535-7aa8-4578-b7ba-772439106e6b

-- Generated from ChapterPinDoubleCover.lean — solution of BookProof.ChapterPinDoubleCover.etaZ_eq_mink
import Mathlib
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterPinDoubleCover



open Matrix


open BookProof.ChapterA3

set_option maxHeartbeats 1000000 in
theorem solution : etaZ = Matrix.of (fun μ ν => minkowskiZ μ ν) := by
 decide
