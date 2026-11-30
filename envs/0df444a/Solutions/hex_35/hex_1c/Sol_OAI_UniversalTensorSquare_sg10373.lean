-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg10373
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:14:49.27425+00:00
-- url     : https://prove2.me/submissions/3ede55c1-7934-4fb9-8d57-f65c35b35ef1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_aa.hex_be.Thm_OAI_UniversalTensorSquare_sg6948

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes24
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 24. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg10373_oai : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,3,3,3,1] := by
  exact rowSquare_join (by decide) sg1 sg6948

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg10373_oai := @OAI.UniversalTensorSquare.sg10373_oai
