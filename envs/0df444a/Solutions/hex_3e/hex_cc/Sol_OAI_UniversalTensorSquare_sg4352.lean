-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg4352
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T20:24:55.644935+00:00
-- url     : https://prove2.me/submissions/f3aa81af-59d3-4747-85e9-d4330d603791

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ab.hex_42.Thm_OAI_UniversalTensorSquare_sg231
import Theorems.hex_89.hex_9e.Thm_OAI_UniversalTensorSquare_sg428

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 9. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg4352_oai : RowSquare [8,2,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg231 sg428

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg4352_oai := @OAI.UniversalTensorSquare.sg4352_oai
