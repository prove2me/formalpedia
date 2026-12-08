-- Prove2me | solution 3 for BookProof.ChapterLorentzRealRep.card_ps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:57.203419+00:00
-- url     : https://prove2.me/submissions/7a232e87-5031-4337-9490-1cc1ae91aa42

-- Generated from ChapterLorentzRealRep.lean — theorem BookProof.ChapterLorentzRealRep.card_ps
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRep


open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega
theorem solution : (Finset.univ.image bPs).card = 4 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Finset.univ.image; try unfold bPs; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
