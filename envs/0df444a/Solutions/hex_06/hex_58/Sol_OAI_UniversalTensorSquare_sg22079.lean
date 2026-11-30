-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg22079
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:03:02.689241+00:00
-- url     : https://prove2.me/submissions/a785e171-bcd0-4304-9391-8af9c9aff032

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_33.hex_45.Thm_OAI_UniversalTensorSquare_sg6824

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

lemma sg22079_oai : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,7,3,2,1,1,1] := by
  exact rowSquare_join (by decide) sg6409 sg6824

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg22079_oai := @OAI.UniversalTensorSquare.sg22079_oai
