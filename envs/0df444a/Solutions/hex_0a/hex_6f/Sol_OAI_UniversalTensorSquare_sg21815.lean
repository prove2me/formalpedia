-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg21815
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:23:52.301808+00:00
-- url     : https://prove2.me/submissions/a7adde32-9be4-4fee-8edc-3e880d0035ba

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_e2.hex_4a.Thm_OAI_UniversalTensorSquare_sg7558

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes53
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 53. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg21815_oai : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,6,5,4,4,4,1] := by
  exact rowSquare_join (by decide) sg6154 sg7558

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg21815_oai := @OAI.UniversalTensorSquare.sg21815_oai
