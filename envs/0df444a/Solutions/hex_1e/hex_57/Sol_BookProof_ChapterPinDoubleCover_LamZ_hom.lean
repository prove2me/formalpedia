-- Prove2me | solution 1 for BookProof.ChapterPinDoubleCover.LamZ_hom
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:59:55.558333+00:00
-- url     : https://prove2.me/submissions/85518f2b-7bd2-4e9a-8ed5-2327b23f412f

-- Generated from ChapterPinDoubleCover.lean — solution of BookProof.ChapterPinDoubleCover.LamZ_hom
import Mathlib
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterPinDoubleCover



open Matrix


open BookProof.ChapterA3
open Classical

set_option maxHeartbeats 1000000 in
theorem solution : ∀ S ∈ Omega, ∀ T ∈ Omega, LamZ (S * T) = LamZ S * LamZ T := by
 decide
