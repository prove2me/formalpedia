-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg23914
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T01:15:13.334493+00:00
-- url     : https://prove2.me/submissions/531051d4-c533-4327-b60b-5001c5549851

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_69.hex_a6.Thm_OAI_UniversalTensorSquare_sg8721
import Theorems.hex_4a.hex_8e.Thm_OAI_UniversalTensorSquare_sg9473

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes58
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 58. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg23914_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,4,3,2,2,2,2,2] := by
  exact rowSquare_join (by decide) sg8721 sg9473

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg23914_oai := @OAI.UniversalTensorSquare.sg23914_oai
