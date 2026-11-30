-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33185
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T04:53:41.706692+00:00
-- url     : https://prove2.me/submissions/54bf55be-e09c-4dd0-b021-70486650a157

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_49.hex_9f.Thm_OAI_UniversalTensorSquare_sg17268
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes81
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 81. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg33185_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,8,5,3,3,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20516 sg17268

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33185_oai := @OAI.UniversalTensorSquare.sg33185_oai
