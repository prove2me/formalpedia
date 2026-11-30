-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg21814
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-14T02:32:34.695701+00:00
-- url     : https://prove2.me/submissions/352f50b1-d17c-47d2-b51a-669ef08ac8a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_af.Thm_OAI_UniversalTensorSquare_sg6418
import Theorems.hex_30.hex_58.Thm_OAI_UniversalTensorSquare_sg6783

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

lemma sg21814_oai : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,6,5,4,4,3,2] := by
  exact rowSquare_join (by decide) sg6418 sg6783

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg21814_oai := @OAI.UniversalTensorSquare.sg21814_oai
