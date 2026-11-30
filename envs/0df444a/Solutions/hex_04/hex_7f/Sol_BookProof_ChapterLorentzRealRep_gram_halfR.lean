-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRep.gram_halfR
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-07T16:54:40.020976+00:00
-- url     : https://prove2.me/submissions/1d897972-5110-44bf-ab66-0ee032bab45c

-- Generated from ChapterLorentzRealRep.lean — solution of BookProof.ChapterLorentzRealRep.gram_halfR
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Theorems.hex_70.hex_f9.Thm_BookProof_ChapterLorentzRealRep_gram_half
import Theorems.hex_29.hex_de.Thm_BookProof_ChapterLorentzRealRep_castR_mul
import Theorems.hex_e7.hex_b4.Thm_BookProof_ChapterLorentzRealRep_castR_transpose
import Theorems.hex_be.hex_c6.Thm_BookProof_ChapterLorentzRealRep_castR_trace
open BookProof.ChapterLorentzRealRep



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega

set_option maxHeartbeats 1000000 in
theorem solution :
    ∀ i j : Fin 4, ((bHalfR i)ᵀ * bHalfR j).trace = if i = j then (4 : ℝ) else 0 := by

  intro i j;    rw [ show bHalfR i = castR ( bHalf i ) from rfl, show bHalfR j = castR ( bHalf j )
      from rfl ] ;    rw [ ← castR_transpose, ← castR_mul, castR_trace ] ; norm_num [ gram_half ] ;
