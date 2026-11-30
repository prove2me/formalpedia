-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg7085
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:21:29.528486+00:00
-- url     : https://prove2.me/submissions/f2cd8c4d-9b86-4d00-8d5a-6162e3095df7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 16. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7085_oai : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [5,5,3,3,3,1] := by
  exact rowSquare_join (by decide) sg1006 sg915

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg7085_oai := @OAI.UniversalTensorSquare.sg7085_oai
