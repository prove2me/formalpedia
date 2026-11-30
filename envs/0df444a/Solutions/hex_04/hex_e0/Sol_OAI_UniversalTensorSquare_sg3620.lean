-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg3620
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T05:48:55.93643+00:00
-- url     : https://prove2.me/submissions/1ab73a8f-2f38-479d-86ae-c032824d36fa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_7f.hex_6b.Thm_OAI_UniversalTensorSquare_rowDiagram_eq
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_6a.Thm_OAI_UniversalTensorSquare_sg137
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 7. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg3620_oai : RowSquare [8,3,2,1,1] [3,3,3,2,2,2] := by
  exact rowSquare_join (by decide) sg74 sg589

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg3620_oai := @OAI.UniversalTensorSquare.sg3620_oai
