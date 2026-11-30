-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg29194
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T16:15:11.102838+00:00
-- url     : https://prove2.me/submissions/eba07a14-dcdc-4f28-9312-e9a0272faf65

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334
import Theorems.hex_90.hex_b3.Thm_OAI_UniversalTensorSquare_sg8501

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

lemma sg10175 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [4,3,2,2,2,2,2,2,1,1,1] := by
  exact rowSquare_join (by decide) sg1327 sg1334

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes71
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 71. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg29194_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,3,3,3,3,3,3,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg8501 sg10175

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg29194_oai := @OAI.UniversalTensorSquare.sg29194_oai
