-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34836
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T10:17:29.285538+00:00
-- url     : https://prove2.me/submissions/68ac963b-3c8e-4858-bcad-81d2efa563f6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_85.Thm_OAI_UniversalTensorSquare_sg17329
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes85
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 85. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34836_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,7,5,5,3,3,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20512 sg17329

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34836_oai := @OAI.UniversalTensorSquare.sg34836_oai
