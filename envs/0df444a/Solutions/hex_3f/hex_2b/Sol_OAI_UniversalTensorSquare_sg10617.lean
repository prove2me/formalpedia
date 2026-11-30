-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg10617
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:48:06.944979+00:00
-- url     : https://prove2.me/submissions/a72dc53e-b191-4cc3-91f9-b1599484ee61

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d6.hex_ba.Thm_OAI_UniversalTensorSquare_sg2260
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes25
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 25. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg10617_oai : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [5,3,3,3,3,2,2,1] := by
  exact rowSquare_join (by decide) sg587 sg2260

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg10617_oai := @OAI.UniversalTensorSquare.sg10617_oai
