-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg8626
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T22:23:25.517911+00:00
-- url     : https://prove2.me/submissions/c0cecc99-5108-4372-9745-cf3e680bc594

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 20. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8626_oai : RowSquare [6,5,2,1,1,1,1,1,1,1,1] [4,4,4,4,4,1] := by
  exact rowSquare_join (by decide) sg915 sg1332

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg8626_oai := @OAI.UniversalTensorSquare.sg8626_oai
