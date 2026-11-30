-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg12137
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T02:48:40.470207+00:00
-- url     : https://prove2.me/submissions/15dde976-d078-4dbe-950b-c8c0ea7e9e82

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_9c.hex_bf.Thm_OAI_UniversalTensorSquare_sg2049

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 28. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg12137_oai : RowSquare [8,6,2,2,2,2,1,1] [7,5,3,3,3,1,1,1] := by
  exact rowSquare_join (by decide) sg1202 sg2049

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg12137_oai := @OAI.UniversalTensorSquare.sg12137_oai
