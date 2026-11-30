-- Prove2me | solution 1 for BookProof.BookBrstYangMills.bosOpN_mul
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-07T15:53:08.900561+00:00
-- url     : https://prove2.me/submissions/601b064d-4b9d-4322-a42e-3874016acfb2

import Mathlib
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Definitions.hex_2d.hex_ad.Def_ChapterBookBrstYangMills
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector

set_option autoImplicit false
set_option linter.all false

open BookProof BookProof.BookBrstYangMills in open BookProof.YangMillsGhost in open BookProof.BookBrstYangMills in open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge in
theorem solution {N : ℕ} (S T : Module.End ℂ (FieldPoly N)) :
    bosOpN (S * T) = bosOpN S * bosOpN T := by
  intros
  aesop
