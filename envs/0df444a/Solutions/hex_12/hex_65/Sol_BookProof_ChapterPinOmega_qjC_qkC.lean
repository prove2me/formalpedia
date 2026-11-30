-- Prove2me | solution 1 for BookProof.ChapterPinOmega.qjC_qkC
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T10:00:32.062512+00:00
-- url     : https://prove2.me/submissions/f21b9118-6ab9-4558-b3e6-61d81dbe5aeb

-- Generated from ChapterPinOmega.lean — solution of BookProof.ChapterPinOmega.qjC_qkC
import Mathlib
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Theorems.hex_aa.hex_06.Thm_BookProof_ChapterPinOmega_qj_qk
import Theorems.hex_6b.hex_50.Thm_BookProof_ChapterPinOmega_qiC_eq_cast
import Theorems.hex_51.hex_e3.Thm_BookProof_ChapterPinOmega_qjC_eq_cast
import Theorems.hex_e7.hex_58.Thm_BookProof_ChapterPinOmega_qkC_eq_cast
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
open BookProof.ChapterPinOmega



open Matrix


open BookProof.ChapterA3

set_option maxHeartbeats 1000000 in
theorem solution : qjC * qkC = qiC := by

  rw [qiC_eq_cast, qjC_eq_cast, qkC_eq_cast, ← map_mul, qj_qk]
