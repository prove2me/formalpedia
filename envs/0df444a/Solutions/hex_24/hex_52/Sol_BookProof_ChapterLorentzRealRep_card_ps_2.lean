-- Prove2me | solution 2 for BookProof.ChapterLorentzRealRep.card_ps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:28.836223+00:00
-- url     : https://prove2.me/submissions/5375434e-f4de-45b7-a2aa-dd2a8260f71d

-- Generated from ChapterLorentzRealRep.lean — theorem BookProof.ChapterLorentzRealRep.card_ps
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRep


open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega
theorem solution : (Finset.univ.image bPs).card = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
