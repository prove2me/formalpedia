-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33371
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T05:10:10.942312+00:00
-- url     : https://prove2.me/submissions/5746abfa-6170-44c1-9dbb-abe53de0a003

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_46.Thm_OAI_UniversalTensorSquare_sg17277
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes82
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 82. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg33371_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,8,3,2,2,2,2,2,1] := by
  exact rowSquare_join (by decide) sg20511 sg17277

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33371_oai := @OAI.UniversalTensorSquare.sg33371_oai
