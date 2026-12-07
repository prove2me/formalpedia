-- Prove2me | solution 2 for BookProof.ChapterLorentzRealRep.castR_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:36:53.289835+00:00
-- url     : https://prove2.me/submissions/836dab1b-98fd-4ac5-8d60-2c06a8a8bda5

-- Generated from ChapterLorentzRealRep.lean — theorem BookProof.ChapterLorentzRealRep.castR_mul
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRep


open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega
theorem solution (A B : Matrix (Fin 4) (Fin 4) ℤ) : castR (A * B) = castR A * castR B := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
